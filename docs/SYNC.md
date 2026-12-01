# Shared state by replay

Several visitors share one state, with no merge logic. A single writer, the sequencer, puts
messages into one ordered, append-only log on the server. Every tab replays that log with the
same compiled Lean step function and shows its own unconfirmed messages on top (the optimistic
view). A multi-user interleaving is then just a list of (sender, message) entries. So a rule an
app has proved for every such list holds for the shared state each tab's program hands to its
view, whatever the server and the network do. Section 5 says exactly what is proved, about what,
and what is not.

```
 tab A                                sequencer                       tab B
 confirmed = replay of log[0, seen)   log = [(sender, message), ...]  confirmed = replay of log[0, seen')
 view      = confirmed + pending      appends a message only if it    view      = confirmed + pending
                                      is the next one of its sender;
                                      does not run the app
        --- my pending messages; the log from `seen` --->
        <------------- a slice of the log ---------------
```

What this version is: a library, a sample app and their proofs and tests. The log lives in the
memory of the server process and is gone when the process ends. There is no login: a visitor is a
tab, and a reload is a new visitor. No page of the site uses it yet.

| Module | What it is | Its theorems |
|---|---|---|
| `LeanUI.Sync` | `Machine` (the shared step), `Op`, the model sequencer `Server`, `Client` (one tab), `Codec` | `LeanUI.Proofs.Sync` |
| `LeanUI.Sync.Sequencer` | the sequencer a server runs (an array and a hash map) | `LeanUI.Proofs.SyncSequencer` |
| `LeanUI.Sync.Proto` | the text format of the round trips | `LeanUI.Proofs.SyncProto` |
| `LeanUI.Sync.Room` | everything a server decides about a request, as pure functions: identity, epochs, limits | `LeanUI.Proofs.SyncRoom` |
| `LeanUI.Sync.App` | `Shared`: a shared app as an ordinary `Program` (the tab's side of the round trips) | `LeanUI.Proofs.SyncApp` |
| `LeanUI.Server.Sync` | `SyncRoom.route`: the HTTP route around the room's functions | none: tested |
| `examples/Together.lean` | the sample: a sign-up sheet | `examples/TogetherProofs.lean` |

```
lake build                               # checks every proof (the proof modules are default targets)
.lake/build/bin/leanui-sync-tests        # [--long] [--seed N]: the simulation
.lake/build/bin/leanui-server-tests      # the route of a room, among the server's tests
```

The JavaScript runtime and the patch protocol (`docs/PROTOCOL.md`) know nothing about shared
state: a shared app is a `Program` that uses `Cmd.fetch` and `Sub.every`.

## 1. Writing a shared app

`examples/Together.lean` is a sign-up sheet: a few shifts with a fixed number of seats; a visitor
takes a seat, leaves theirs, or clears the sheet. Its theorems are in a second module,
`examples/TogetherProofs.lean`. The two start like this:

```lean
module                                           -- examples/Together.lean
public import LeanUI
public import LeanUI.Sync.App
meta import LeanUI.Syntax                        -- for a view written as a template
@[expose] public section
```

```lean
module                                           -- examples/TogetherProofs.lean
public import Together
public import LeanUI.Proofs.Sync                 -- Machine.run_inv
public import LeanUI.Proofs.SyncApp              -- Shared.shown_inv, Shared.after
@[expose] public section
```

The definitions must be exposed (`@[expose]`). With the plain `public section` of the guide the
app builds and runs, but a proof in another module cannot unfold its `step` or its `machine`.

**The machine** is the shared half of the app: a state and a step. The step is told who sent
each message: the id the sequencer recorded with the log entry, after it checked the tab's
secret. (Together's is in the namespace `Together.Seats`.)

```lean
structure State where
  seats : List (Nat × Nat) := []                 -- (shift, visitor), in the order the seats were taken

inductive Msg where
  | take (shift : Nat) | leave | clear

def step (who : Nat) : Msg → State → State
  | .take k, s =>
    if (taken k s).length < cap k && !(holders s).contains who then { seats := s.seats ++ [(k, who)] } else s
  | .leave, s => { seats := s.seats.filter (·.2 != who) }
  | .clear, _ => {}

def machine : Sync.Machine State Msg := { init := {}, step }
```

Rules for a machine, which nothing checks for you:

* The step has no effects: it returns a state and no command, so a tab may replay a message any
  number of times.
* Every tab must compute the same state from the same log. Keep the state and the step to `Nat`,
  `Int`, `String`, `List` and the like. No `Float`: its results can differ between builds.
* The step must make sense for any message from any sender. Whoever has joined can put any
  string into the log under their own id.

**The codec** writes a message into the log and reads it back. A string that does not decode
changes nothing (`Machine.wire`), so `dec` should refuse everything that is not a message. An
encoded message may be any text of at most 1,000 bytes (`Proto.maxMsgBytes`); a longer one is
never queued. Every tab runs `dec` on every entry of the log, whoever wrote it, so it should be
cheap on any input (Together's does not read a shift number of more than three digits). Nothing
proves that `dec` reads back what `enc` wrote; a message has the effect its user chose only if
it does.

```lean
def codec : Sync.Codec Msg := { enc, dec }       -- "t 2", "l", "c"
```

**The app** adds what stays in the tab: local state `L`, the UI's messages `ι`, how a UI message
changes the local state and which shared messages it sends, and the view.

```lean
abbrev Msg := Sync.Msg Ui                        -- the program's messages: the UI's, ticks, responses

def app : Sync.Shared Seats.State Seats.Msg Unit Ui :=
  { machine := Seats.machine, codec := Seats.codec, initLocal := fun _ => (), update := uiUpdate, view }

def program : Program (Sync.Model Seats.State Unit) Msg := app.program
```

`update : ι → L → σ → L × List μ` sees the shared state the tab shows now. `view : L → σ → Status →
Html (Sync.Msg ι)` wraps its handlers in `.ui`. `program` is built and served like any other
LeanUI app.

`Sync.Msg.online` is **the offline switch**: a control a view may offer (Together has a
checkbox). It is not the browser's connection state. While it is off, the tab sends nothing and
drops the replies that still arrive; what its user does stays pending.

**The status** is what a view may show about the connection (`Sync.Status`):

| Field | Meaning |
|---|---|
| `id : Option Nat` | the tab's id once it has joined ("Visitor 3"); `none` before |
| `online` | the offline switch is on |
| `lost` | the log this tab replayed is gone (the server was restarted, or the room started over at a limit); the tab has stopped, and a reload joins the new log as a new tab |
| `paused` | no input for three minutes: the tab has stopped asking, until the next input |
| `pending` | own messages the log has not confirmed |
| `full` | the queue of unconfirmed messages is full (500): shared messages are not queued until some are confirmed |
| `seen`, `syncs`, `replays`, `errors` | log entries received; replies applied; replies that put other tabs' entries under pending messages; requests that failed, whose reply could not be read, or that were given up |

Before the tab has an id, after the log is lost and while the queue is full, the program drops
the shared messages `update` returns (the local state it returns is kept). A view should disable
its controls then, as Together does. The shared messages of one UI message are taken one by one:
with room for fewer, only the first ones are queued, and one of more than 1,000 bytes is left
out alone, with nothing in the status to show it.

**The server** keeps a room and mounts its route in front of the app's files:

```lean
let room ← SyncRoom.new                          -- or SyncRoom.new { maxLog := 2000 }
serve {} (Route.under "/together" (Route.first [room.route, Static.route { root := "dist/together" }]))
```

The tab asks `join`, `sync` and `wait` relative to its page, so the page must be served at a URL
that ends in `/` (`Static.route` redirects `/together` there). A room knows nothing about the
app: it orders strings. The page's flags choose the transport: `"poll"` is plain polling,
anything else is long poll (section 4). A page sets its flags where it starts the app:
`LeanUI.start({ flags: "poll" })` in its script (the page `tools/build-app.sh` writes passes
none), or `Site.flags` for a page the server renders.

**A rule.** Prove it for the step, get it for every list of entries with `Machine.run_inv`, and
for the shared state the real program hands to its view with `Shared.shown_inv`:

```lean
def Ok (s : State) : Prop := (holders s).Nodup ∧ ∀ k, (taken k s).length ≤ cap k

theorem step_ok (who : Nat) (m : Seats.Msg) (s : State) (h : Ok s) : Ok (step who m s)

theorem run_ok (es : List (Nat × Seats.Msg)) : Ok (machine.run machine.init es) :=
  machine.run_inv Ok ⟨List.nodup_nil, fun _ => Nat.zero_le _⟩ step_ok es

theorem program_ok (flags : String) (msgs : List Together.Msg) :
    Ok (Together.app.shown (Together.app.after flags msgs)) :=
  Together.app.shown_inv Ok run_ok flags msgs
```

`program_ok` reads: after every list of the program's messages (clicks, timer ticks, responses of
any status and any body), the sheet the program hands to its view has no shift with more people
than seats and no visitor id in two seats. "Nobody holds two seats" is about ids, which are tabs:
the rule cannot know that two tabs are one person.

`tests/Sync.lean` has two more apps of a few lines each (`board`, whose messages are arbitrary
text, and `twice`, which has local state and sends two shared messages per event), and helpers
that drive one tab of any shared app against the room's functions (`Prog.open_`, `Prog.tell`).
The helpers are part of the test executable's own module: a test of another app copies them.

**What a shared app cannot do in this version.** `Shared.update` returns no command and the
wrapper owns the subscriptions, so a shared app cannot focus a field, use storage or run a timer
of its own. `update` gets neither the tab's id nor the status; only the view does. The flags
string is compared whole with `"poll"`, and the same string goes to `initLocal`. `Sync.Msg`
clashes with an app's own `Msg` when both namespaces are open.

## 2. The round trips

`LeanUI.Sync.Proto` is the format, used by both sides. A body is **rows** separated by line
breaks (U+000A); a row is **fields** separated by single spaces; a field is a decimal number or
an escaped message. Escaping writes a backslash as `\\`, a line break as `\n` and a space as
`\s`, so no message text can end a field or a row: a message with a line break stays one message.

| Request | Body | Reply (200) |
|---|---|---|
| `POST join` | empty | one row: `<id> <secret> <epoch>` |
| `POST sync` | `<epoch> <id> <secret> <start> <firstSeq>`, then one row per pending message it carries | `<epoch> <start>`, then one row `<sender> <message>` per log entry from index `start` |
| `POST wait` | the same as `sync` | the same as `sync`; the server may hold the request while it has nothing to return |

One request does both directions: "my pending messages; the log from where I am". `start` is the
number of log entries the tab has. The message in row `k` is the tab's own message number
`firstSeq + k`, counted from 0; the sequencer appends a message only if it is the next one of its
sender, so a request may be sent again, arrive twice or arrive out of order. A tab sends a prefix
of its pending messages: at most 200 messages and 1,000 bytes of them (as UTF-8, before escaping)
per request.

```
POST /together/sync                      200
7731 3 2914...8801 40 5                  7731 40
t\s0                                     1 l
l                                        3 t\s0
                                         3 l
```

Other answers: `409` the request's epoch is over (the tab shows `lost`); `403` an id this epoch
did not give out, or not its secret; `400` not a request (or not UTF-8); `413` too large. Every
answer of the room has `Cache-Control: no-store`. Two answers on these paths are not the room's
and do not have it: the adapter's `413` for a body over `Config.maxBody`, and the `404` for a
request that is not a `POST`.

The decoders refuse a body they cannot read whole. They are lenient in what counts as a number
(`String.toNat?` also reads `07` and `1_0`), and a backslash before any other character stands
for that character.

## 3. The room

`LeanUI.Sync.Room` is a state and one pure function per kind of request, each from a state to the
new state and an answer: `Room.join`, `Room.sync` (a gate, `Room.admit`, then the sequencer's
work, `Room.accept`) and `Room.resume` (a held request is answered). `Room.step` applies one of
the three. `LeanUI.Server.Sync` applies `Room.step` to the state in one atomic step
(`IO.Ref.modifyGet`: that is the single writer) and writes the answer with the status and the
body the room gives it (`Answer.status`, `Answer.body`).

**Identity.** `join` gives a tab the next id of the epoch and a secret of 128 bits from the
operating system's random source (`IO.getRandomBytes`). Every later request carries both, the
gate compares them, and what a request submits goes into the log under its own id. So a tab
cannot write as another tab without that tab's secret. The secret travels in every request body:
serve a room over HTTPS.

**Epochs.** One life of the log is an epoch. A new room draws its first epoch at random (64
bits), so tabs of an earlier server process are refused; each time the room starts over the epoch
goes up by one. Every `sync` and `wait` request carries its epoch, and a request for another epoch
is refused with `409`.

**Limits** (`Sync.Limits`, the argument of `SyncRoom.new`). Each one is explicit, and what
happens at each is crude.

| Limit | Default | At the limit |
|---|---|---|
| `maxBytes`: bytes of a request body | 2,400 | refused with `413`; nothing changes |
| `maxMsgs`: messages in a request | 200 | refused with `413`; nothing changes |
| `maxMsgBytes`: bytes of a request's messages together (as UTF-8, before escaping) | 1,000 | refused with `413`; nothing changes. So no log entry is longer than this |
| `maxReply`: log entries in a reply | 500 | the reply carries the first 500 from the request's `start`. A long-poll tab asks again at once; a polling tab with nothing to send, at its next tick (300 ms) |
| `maxWaiting`: requests held at once | 64 | one more `wait` is answered at once with what there is; that tab issues it again at its next tick (every 2 s): polling |
| `maxIds`: ids given out in an epoch | 1,000 | the next `join` starts the room over, and is its first id |
| `maxLog`: log entries in an epoch | 10,000 | a request that would make the log longer appends nothing, starts the room over and gets `409` |
| `waitMs`: how long a request is held | 5,000 ms | answered with what there is, usually nothing |

The products are what a server and a tab have to carry. A log holds up to `maxLog × maxMsgBytes`
bytes of messages (10 MB with the defaults), which every tab that opens downloads and replays;
a reply holds up to `maxReply × maxMsgBytes` (0.5 MB), which escaping at most doubles on the
wire. In Chromium on localhost a new tab needed six to seven times as long to catch up on a full
log of the longest entries as on a full log of short ones (2.5 s against 0.4 s; CI machine, to be
re-measured on the reference Mac). The defaults of `maxMsgs` and `maxMsgBytes` are what a tab
sends at most (`Proto.request_fits`), and the default of `maxBytes` leaves room for the largest
body such a request can have (about 2,300 bytes; tested, not proved).

A room that **starts over** takes the next epoch and drops its log and its ids. Every tab of the
old epoch gets `409` at its next request, shows `lost` and stops; what it had pending never
reaches a log. Requests the old room held are answered `409` at once.

What follows from that, and is not prevented: anyone can join; anyone can make the room start
over, by joining 1,000 times or, with far fewer requests, by filling the log (fifty requests of
200 messages each fill it, and the next message starts the room over); anyone who has joined can
keep 64 requests held, which turns long poll into polling for everybody else. Every `join` that
reaches the room uses up an id, also when its reply is lost, and every page load is a `join`: in
ordinary use too, the load after the thousandth of an epoch starts the sheet over for everybody.
The HTTP adapter reads a request body of up to `Config.maxBody` (1 MiB by default) before the
room sees its size, and the room reads a body of up to `maxBytes` inside its atomic step before
it can refuse it (a number in it may have as many digits as the body has bytes). The limits of a
room should not be set below what a tab sends (up to 200 messages and 1,000 bytes of them, in a
body of up to about 2,300 bytes), or the tab's own requests are refused.

## 4. The tab

`Shared.program` owns the `Client`, the requests and one timer.

**Transports.** With long poll, the default, the tab keeps one `wait` request open, which the
server answers when the log grows or after `waitMs`, and sends its own messages with a `sync`
request as soon as there are any. With the flags `"poll"` it sends one `sync` request at every
tick of its timer (300 ms), and one at once when its user sends a shared message. Replies may
overlap and arrive in any order: the tab uses only the entries past what it has, and ignores a
reply that would leave a gap.

**Long poll needs a connection per tab.** A browser opens about six connections to one host over
HTTP/1.1, which is what the native server speaks, and all tabs of one browser profile share them.
A long-poll tab keeps one of them busy almost all the time: a waiting request that was held is
issued again the moment it is answered. So on such a server:

* with six long-poll tabs of one profile, a tab's own `sync` request waits in the browser until a
  waiting request ends, and a click shows in the other tabs only after up to `waitMs`;
* a seventh tab took about `waitMs` to load, and clicks took as long as with six (in one earlier
  run, one click in 24 took twice as long);
* an eighth tab did not load within two minutes while the other seven stayed open.

Polling does not have this limit, and neither should a server that speaks HTTP/2 to the browser,
as a proxy in front of the native server may (not measured). For local use with more than five
tabs of one browser, use the flags `"poll"`.

Measured in Chromium against the native server on localhost, with the defaults and all tabs in
one browser context (CI machine, to be re-measured on the reference Mac). From a click in one tab
to its showing in another: five long-poll tabs, 30 to 105 ms; six, 4.6 to 4.7 s for every click,
which is `waitMs` less the time since the requests were issued; seven, the same; seven polling
tabs, 260 to 310 ms. Loading tabs one after another: the first six long-poll tabs, 24 to 44 ms
each; the seventh, 4.2 to 4.5 s; the eighth had not loaded after one to two minutes, in three
runs of three; nine polling tabs, 26 to 39 ms each.

**No request in a loop.** A request follows a `sync` or `wait` reply at once only if the reply
carried log entries, or if it was the `wait` request and the timer has ticked since it was
issued. Otherwise the next request waits for a tick of the timer (2 s with long poll) or for the
user: a shared message is sent at once, and the offline switch and the input that resumes a
paused tab start what should be in flight. A message of the app's UI that stays in the tab (a
keystroke in a draft field, say) starts no request. So a server that answers at once with
nothing, or with an error, is asked again at the pace of the timer, and once more for each of
those inputs.

**A request with no answer is given up** after 30 s (`giveUpMs`): the tab counts a failed
request and asks again, so a connection that hangs cannot stall it for good. An answer that still
arrives is taken like any other reply. `waitMs` must stay well below 30 s. The tab cannot abort
the request it gives up (there is no command for that), so the browser keeps its connection
until the browser itself ends it.

**An idle tab stops asking.** After three minutes without input from its user (`idleMs`) the tab
issues no request and stops its timer (`Status.paused`). The next input resumes it: any message
of the app's UI, or the offline switch.

**The queue is bounded.** A tab keeps at most 500 unconfirmed messages (`maxPending`). While the
queue is full, shared messages are not queued and `Status.full` says so. With room for fewer
messages than a UI message sends, the first ones are queued.

All these times are counted in ticks of the tab's timer. A browser that slows the timers of a
background tab stretches them.

## 5. What is proved, tested and trusted

Every theorem named here is checked by `lake build`, with no `sorry`, and sits under
`#guard_msgs in #print axioms` at the end of its module: the build fails if one of them ever
depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The names are in the
namespace `LeanUI.Sync` (the proof modules add to it, so that one can write `machine.run_inv`
and `app.shown_inv`); the sample's are in `Together.Proofs`. Each theorem's doc comment is its
statement in words; the tables below are summaries.

### Proved about the real program

These are about `Shared.program`, the `Program` a browser runs, and about **every list of its
messages**: UI events, timer ticks, the offline switch, and responses of any status and any body
to `join`, `sync` and `wait`. They assume nothing about the server, the network, other tabs or
identity.

| Theorem | Statement |
|---|---|
| `Shared.shown_is_run` | For every shared app, every flags string and every list of the program's messages, the shared state the program hands to the app's view is the app's machine over strings (`Machine.wire`: a string that does not decode is skipped) run from `init` over some list of (sender, string) entries. |
| `Shared.shown_inv` | So a property proved for the app's machine after every list of (sender, message) entries holds for that state. |
| `Shared.pending_le` | After every such list the tab holds at most `maxPending` unconfirmed messages. |
| `Together.Proofs.program_ok` | The sheet Together's program hands to its view never has a shift with more people than seats, and never a visitor id in two seats. |

Not said by these: anything about the `Html` a view builds from that state; that two tabs show
the same; that what a user did is in the state. A server that lies can break the last two. What
is trusted for them: that the runtime runs a program as `Shared.after` does (`init` once, then
`update` on one message at a time, and `view` of the model it has). That is `LeanUI.App`, which
`tests/Sync.lean` checks on one short run in the DOM model, and in a browser `runtime/leanui.js`.

### Proved for a model with one honest log

`LeanUI.Proofs.Sync` models the whole system: one sequencer, a client for every id, and any list
of four kinds of events, in any order: a user acts; an op of a client reaches the sequencer (any
of its ops, any number of times, or never); a client receives a slice of the log (any slice, at
any time: stale, overlapping, repeated); and something else submits an op under any id, with any
number and any message (`inject`). **Assumed by the model**: there is one log, it only grows and
is never lost; every reply is a slice of it; a client's state changes only through `Client.act`
and `Client.receive`; everybody runs the same step. "A user acts" is `Client.act`: in the real
program that is a shared message the tab queued. One it did not queue (no id yet, the log lost,
the queue full, a message of more than 1,000 bytes) is not an act of the model, and no theorem
below is about it.

| Theorem | Statement |
|---|---|
| `Sys.screen_eq_run` | After every list of events, what client `i` shows is the machine run from `init` over the log prefix it has received, followed by its own pending messages, each with sender `i`. |
| `Sys.screen_inv`, `Sys.wire_screen_inv` | So a property proved for every list of entries holds on every screen: optimistic, stale or caught up. |
| `Sys.agree` | Two clients that have both received the whole log and have nothing pending show the same state: the replay of the log. |

For client `i`, and only for lists of events in which nothing but client `i` submits under id `i`
(`OwnId i`):

| Theorem | Statement |
|---|---|
| `Sys.log_once_in_order` | The messages the log holds under id `i` are the first messages user `i` did, each once, in the order they were done. How many of them there are is not part of it. |
| `Sys.nothing_lost` | User `i`'s messages in the log prefix `i` has received, followed by `i`'s pending messages, are exactly what user `i` did, in order: on `i`'s own screen nothing is lost or doubled. It does not say that a pending message is ever delivered. |
| `Sys.can_converge` | There is a continuation with no new user action and no injection (deliver what is outstanding, then one reply each) after which every listed client has nothing pending, has the whole log, and shows its replay. This is the existence of a schedule, not a promise that a network follows it. |

`Sequencer.log_eq` and `Sequencer.slice_eq`: the sequencer a server runs holds the model's log
and answers with the model's slices, after any list of submissions.

### Proved about the room and the format, each on its own

`LeanUI.Proofs.SyncRoom`, for every state of a room, every body and every setting of the limits.
These are about what the room's functions answer and the state they leave. The lists of requests
are folds of `Room.step`, the function the route applies.

| Theorem | Statement |
|---|---|
| `Room.sync_refuses` (with `Room.admit_ok_iff`, `Room.sync_error`) | A body that is not a request, or is one for another epoch, or one without the secret of its id, leaves the state exactly as it was, and is answered with a refusal. |
| `Room.accept_eq_model`, `Room.resume_eq_model` | An admitted request does what the model sequencer does, in a room that satisfies its invariant (`Room.Inv`) and for a request that leaves the log within `maxLog`: the log afterwards is the model's `submit` folded over the request's ops, and the answer is the model's slice from the request's `start`. (Or the request is held: only if it may wait, the slice is empty and fewer than `maxWaiting` are held.) A held request is answered with the model's slice. |
| `Room.join_fresh` | Within the limit, `join` gives the next id (one more than the number of ids given out), with the given secret, and changes nothing else. |
| `Room.step_spares`, `Room.run_spares` | For as long as the epoch lasts, a request that does not carry the secret of id `j` under id `j` leaves the log entries under id `j`, and `j`'s secret, as they are, and so does every list of such requests. (Such a request can still start the room over, which drops every entry: a `join` at `maxIds`, or another tab's request at `maxLog`.) |
| `Room.admit_tooLarge`, `Room.entries_le`, `Room.sync_not_hold`, `Room.join_full`, `Room.accept_log_full` | The answers and the states at the limits: a body over `maxBytes`, or with more than `maxMsgs` messages or `maxMsgBytes` bytes of them, is answered "too large" (and, by `Room.sync_error`, changes nothing); no answer carries more than `maxReply` entries; with `maxWaiting` requests held, no further request is held; at `maxIds` a `join`, and at `maxLog` a request that would add entries, starts the room over. Not in these theorems: the status codes in the table of section 3 (the route's), what a tab does next (the wrapper's), and `waitMs` (the route's alone). Those are tested. |
| `Room.inv_run`, `Room.epoch_le_run` | From a new room whose limits allow at least one id, after every list of requests with any bodies, the invariant holds: the room is within `maxLog`, `maxIds` and `maxWaiting`, its table of sequence numbers is right, its log holds nothing under an id that has not been given out, and no entry is longer than `maxMsgBytes`. And the epoch never goes down. |

`LeanUI.Proofs.SyncProto`, for every text:

| Theorem | Statement |
|---|---|
| `Proto.unescape_escape`, `Proto.escape_field` | An escaped message holds no space and no line break, and unescapes to itself. |
| `Proto.decodeJoin_encodeJoin`, `Proto.decodeRequest_encodeRequest`, `Proto.decodeReply_encodeReply` | Decoding the encoding of any join reply, request or reply gives it back, whatever text its messages hold. |
| `Proto.request_ops_prefix`, `Proto.request_fits` | The ops of the request a tab builds are a prefix of what the tab has to send: its own id, its oldest pending messages, numbered from the right number. It carries at most 200 messages and 1,000 bytes of them. |

`Room.inv_run` (nothing is recorded under an id before it is given out) and `Room.run_spares`
(after that, only requests that carry its secret write under it) are what the model's `OwnId`
comes to on a server, and `Room.accept_eq_model` is what "replies are slices of one log" comes
to, for as long as an epoch lasts. **No theorem joins the pieces**: that tabs, route and network
together behave like the events of the model is not proved. The route, HTTP, the browser and the
runtime are in between.

About Together's step alone: `step_other` (a take or a leave moves only its sender's seat),
`step_clear` (a clear empties the sheet, whoever sends it), `take_full_noop` and
`take_seated_noop` (a take in a full shift, or by a visitor who holds a seat, does nothing).

### Tested

`leanui-sync-tests` (in CI) runs the compiled code, deterministic from a seed:

* the format on 4,000 random requests, replies and join replies (texts with line breaks, spaces,
  backslashes, control characters, characters outside ASCII, and empty ones);
* the room's functions against hostile requests (an id nobody was given, a wrong secret, an old
  epoch, malformed and oversized bodies, huge numbers, requests replayed and reordered, a tab far
  ahead or far behind) and at each limit, the ones in bytes with characters of more than one
  byte;
* a forged request under another tab's id (when requests carried no secret, one such request
  made that tab's pending change vanish): it is refused, and the victim's change reaches the log;
* a client with 1,100 pending messages, and the program offline for 1,100 clicks;
* what the wrapper owes an app, on an app with local state that sends two shared messages per
  event; the wrapper's rules for when a request is issued, given up or not issued, one by one;
* the real program against the room over the text format, through a simulated network that
  delays and reorders, fails requests, loses responses, answers with error pages and lets
  requests hang: after a spell of fair delivery every tab is caught up and shows the replay of
  the log, with everything its user did in the log once and in order;
* the program fed arbitrary responses; the program under the real runtime in the DOM model (one
  short run); both sequencers side by side.

`leanui-server-tests` (in CI) calls the route with real waiting: the statuses and the
`no-store` header, a `sync` that is answered at once with nothing, a held request that is
woken, one that times out, one beyond the cap, one held by a room that starts over, eight
readers and a writer at once, and a join and a sync over `Std.Http`'s in-memory transport.

Not tested here: what Together's view renders (which controls it disables, what it says when the
log is lost). Its view is a placeholder for the page, whose browser test will look at it.

No browser test comes with the library: those come with the page.

### Trusted, or outside

* **Delivery.** That a pending message reaches the log and that a tab catches up depends on the
  network. It is tested on simulated runs only.
* **Durability.** There is none. When the server process ends or the room starts over, the log
  is gone, and so is what tabs of the old epoch had pending.
* **Whether a user got what they clicked.** The rule of the sheet is not the user's intent: a
  take in a full shift does nothing, and anyone's clear empties the sheet. A shared message the
  program does not queue never reaches a log: before the tab has an id, after the log is lost,
  while the queue is full, or when the message is longer than 1,000 bytes (the last without
  anything in the status). And that an app's `dec` reads back what its `enc` wrote is not
  proved; for Together it is tested on examples.
* **The secret.** That it is not guessed (128 bits from `IO.getRandomBytes`, which is trusted;
  the room compares secrets with ordinary equality, not in constant time) and not read on the
  way. Whoever has a tab's secret can write as that tab.
* **The glue between the proved functions and HTTP**: `LeanUI.Server.Sync`, `LeanUI.Server.Run`
  and `Std.Http`, the browser's `fetch`, `runtime/leanui.js` and `LeanUI.App`.
* **The server process under many or slow connections.** The room bounds what it keeps, and a
  held request waits on a promise. What the process does with its connections is
  `Std.Http`'s and the runtime's, the same for every route, and none of a room's limits covers
  it: `LeanUI.Server.Run` keeps `Std.Http`'s limit of 1,024 connections, and a client that asks
  for a response and does not read it keeps its connection. In a test on localhost, 1,100
  clients that asked for the app's 1.3 MB file and did not read it kept the server from
  answering anyone else for as long as they stayed, and its memory grew to about 880 MB; with
  500 such clients it kept answering. Nothing was measured behind a proxy. Since the log lives
  in this process, whatever stops the process ends the log.
* **The text format on bodies no encoder wrote.** The decoders are total and refuse what they
  cannot read whole; nothing more is specified.
* **That every build computes the same step.** Tabs replay the log with the wasm64 build; the
  tests run the native build of the same definitions. The sequencer does not run the step at
  all. (Outside CI, `leanui-sync-tests` was also built to wasm64 and run under Node: on the
  seeds compared, it printed what the native build printed.)
* **The usual base**: Lean's kernel, which checks the proofs; Lean's compiler and the C and wasm
  toolchains, which turn the same definitions into the code that runs; the compiled `Array` and
  `Std.HashMap`.
