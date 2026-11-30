module
public import LeanUI.Html
import all LeanUI.Html
public import Together
public meta import Together
public meta import LeanUI.Sync.App
public import TogetherProofs
public import LeanUI.Proofs.Sync
public import LeanUI.Sync.App
/-!
# What a view shows and offers (spike)

A small semantics of an `Html Msg` value, to state theorems about a real `view` for *every* model:
which nodes are on screen (`nodes`: `lazy` nodes forced, no children under a void element), what
the DOM shows for an attribute (`attr?`: the last one of that name, as `LeanUI.Diff.findAttr` and
`LeanUI.Render` do), which listener answers an event (`on?`, last one too), and which messages the
screen can send (`Fires`, `Sends`).

It says nothing about the diff, the command buffer, `runtime/leanui.js`, CSS or the browser: a
theorem stated with it is about the value `view m`.
-/
@[expose] public section
namespace LeanUI.Screen
variable {Msg : Type}

mutual
/-- Every node on screen, in document order: the subtrees of the view, each `lazy` node replaced
by what it renders, and no children under a void element (`effectiveKids`). -/
def nodes : Html Msg → List (Html Msg)
  | .text s => [.text s]
  | .elem ns tag attrs kids => .elem ns tag attrs kids :: (if isVoid tag then [] else nodesArr kids)
  | .lazy _ _ r => nodes (r ())
def nodesArr : Array (Html Msg) → List (Html Msg)
  | ⟨l⟩ => nodesList l
def nodesList : List (Html Msg) → List (Html Msg)
  | [] => []
  | k :: ks => nodes k ++ nodesList ks
end

theorem nodesList_eq (l : List (Html Msg)) : nodesList l = l.flatMap nodes := by
  induction l with
  | nil => simp [nodesList]
  | cons k ks ih => simp [nodesList, ih]

theorem nodesArr_eq (a : Array (Html Msg)) : nodesArr a = a.toList.flatMap nodes := by
  cases a; simp [nodesArr, nodesList_eq]

@[simp] theorem nodes_text (s : String) : nodes (.text s : Html Msg) = [.text s] := by simp [nodes]
@[simp] theorem nodes_lazy (k : Option String) (d : Dep) (r : Unit → Html Msg) :
    nodes (.lazy k d r) = nodes (r ()) := by simp [nodes]
theorem nodes_elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    nodes (.elem ns tag attrs kids) =
      .elem ns tag attrs kids :: (if isVoid tag then [] else kids.toList.flatMap nodes) := by
  simp [nodes, nodesArr_eq]

/-- A node is on screen under an element iff it is the element or on screen under a child (none
for a void element). -/
theorem mem_nodes_elem {e : Html Msg} {ns : Ns} {tag : String} {attrs : Array (Attr Msg)} {kids : Array (Html Msg)} :
    e ∈ nodes (.elem ns tag attrs kids) ↔
      e = .elem ns tag attrs kids ∨ (isVoid tag = false ∧ ∃ k ∈ kids, e ∈ nodes k) := by
  rw [nodes_elem]
  cases h : isVoid tag <;> simp

/-- `isVoid`, as a membership test that `simp` can run on a literal tag. -/
theorem isVoid_eq (tag : String) : isVoid tag =
    ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"].contains tag := by
  change isVoid tag = voidElements.contains tag
  by_cases h : tag ∈ voidElements
  · simp only [voidElements, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  · have h' : voidElements.contains tag = false := by simpa using h
    rw [h']
    simp only [voidElements, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    unfold isVoid
    split <;> simp [h]

/-! ## What the DOM shows for a node -/

/-- The value of an attribute: the last one of that name (`setAttribute` keeps the last). -/
def attr? (name : String) : Html Msg → Option String
  | .elem _ _ attrs _ => attrs.findSomeRev? fun | .attr n v => if n == name then some v else none | _ => none
  | _ => none

/-- The listener for an event: the last one for that event. -/
def on? (event : String) : Html Msg → Option (Handler Msg)
  | .elem _ _ attrs _ => attrs.findSomeRev? fun | .on e h => if e == event then some h else none | _ => none
  | _ => none

def tag? : Html Msg → Option String
  | .elem _ tag _ _ => some tag
  | _ => none

/-- The texts under a node, in document order. -/
def texts (h : Html Msg) : List String := (nodes h).filterMap fun | .text s => some s | _ => none

/-- `Node.textContent`. -/
def textContent (h : Html Msg) : String := String.join (texts h)

/-- The nodes on screen with this `id`: what `document.getElementById` and `#id` look among. -/
def byId (id : String) (h : Html Msg) : List (Html Msg) := (nodes h).filter (attr? "id" · == some id)

theorem mem_byId {id : String} {h e : Html Msg} : e ∈ byId id h ↔ e ∈ nodes h ∧ attr? "id" e = some id := by
  simp [byId]

/-! ## What the screen offers -/

/-- The node answers the DOM event `event`, carrying `payload`, with `msg`. -/
def Fires (e : Html Msg) (event payload : String) (msg : Msg) : Prop :=
  ∃ h, on? event e = some h ∧ h.decode payload = some msg

/-- Some listener on screen can produce `msg`, for some event and payload. (Listeners only: a
`data-link` anchor, a subscription or an effect's reply send messages too, and are not here.) -/
def Sends (h : Html Msg) (msg : Msg) : Prop := ∃ e ∈ nodes h, ∃ event payload, Fires e event payload msg

/-- Every listener of an element, shadowed ones included: enough for "the screen only sends…". -/
def listeners : Html Msg → List (String × Handler Msg)
  | .elem _ _ attrs _ => attrs.toList.filterMap fun | .on e h => some (e, h) | _ => none
  | _ => []

theorem on?_mem_listeners {event : String} {e : Html Msg} {h : Handler Msg} (hon : on? event e = some h) :
    (event, h) ∈ listeners e := by
  cases e with
  | elem ns tag attrs kids =>
    simp only [on?, Array.findSomeRev?_eq_findSome?_reverse] at hon
    obtain ⟨a, ha, hf⟩ := Array.exists_of_findSome?_eq_some hon
    simp only [listeners, List.mem_filterMap]
    refine ⟨a, by simpa using ha, ?_⟩
    cases a <;> simp at hf ⊢
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨rfl, rfl⟩
  | text _ => simp [on?] at hon
  | «lazy» _ _ _ => simp [on?] at hon

/-- If every listener on screen only produces messages satisfying `P`, so does the screen. -/
theorem Sends.of_listeners {h : Html Msg} {P : Msg → Prop}
    (hP : ∀ e ∈ nodes h, ∀ l ∈ listeners e, ∀ payload msg, l.2.decode payload = some msg → P msg)
    {msg : Msg} (hs : Sends h msg) : P msg := by
  obtain ⟨e, he, event, payload, hd, hon, hdec⟩ := hs
  exact hP e he _ (on?_mem_listeners hon) payload msg hdec

/-! ## Pushing a statement about every node through a view

`forall_nodes_elem` and its companions are the `simp` lemmas that turn `∀ e ∈ nodes (view m), P e`
into one goal per node the view can build, wherever the node sits: no positional path is named. -/

theorem forall_nodes_elem {P : Html Msg → Prop} {ns : Ns} {tag : String} {attrs : Array (Attr Msg)} {kids : Array (Html Msg)} :
    (∀ e ∈ nodes (.elem ns tag attrs kids), P e) ↔
      P (.elem ns tag attrs kids) ∧ (isVoid tag = false → ∀ k ∈ kids, ∀ e ∈ nodes k, P e) := by
  simp only [mem_nodes_elem]
  constructor
  · intro h
    exact ⟨h _ (.inl rfl), fun hv k hk e he => h e (.inr ⟨hv, k, hk, he⟩)⟩
  · rintro ⟨h1, h2⟩ e (rfl | ⟨hv, k, hk, he⟩)
    · exact h1
    · exact h2 hv k hk e he

theorem forall_nodes_text {P : Html Msg → Prop} {s : String} : (∀ e ∈ nodes (.text s : Html Msg), P e) ↔ P (.text s) := by
  simp

theorem forall_nodes_lazy {P : Html Msg → Prop} {k : Option String} {d : Dep} {r : Unit → Html Msg} :
    (∀ e ∈ nodes (.lazy k d r), P e) ↔ ∀ e ∈ nodes (r ()), P e := by
  simp

/-! ## `simp` lemmas: reading a concrete node -/

@[simp] theorem attr?_elem (name : String) (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    attr? name (.elem ns tag attrs kids) =
      attrs.findSomeRev? fun | .attr n v => if n == name then some v else none | _ => none := rfl
@[simp] theorem attr?_text (name s : String) : attr? name (.text s : Html Msg) = none := rfl
@[simp] theorem attr?_lazy (name : String) (k : Option String) (d : Dep) (r : Unit → Html Msg) :
    attr? name (.lazy k d r) = none := rfl
@[simp] theorem on?_elem (event : String) (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    on? event (.elem ns tag attrs kids) =
      attrs.findSomeRev? fun | .on e h => if e == event then some h else none | _ => none := rfl
@[simp] theorem on?_text (event s : String) : on? event (.text s : Html Msg) = none := rfl
@[simp] theorem on?_lazy (event : String) (k : Option String) (d : Dep) (r : Unit → Html Msg) :
    on? event (.lazy k d r) = none := rfl
@[simp] theorem not_fires_text (s event payload : String) (msg : Msg) : ¬ Fires (.text s) event payload msg := by
  simp [Fires]
@[simp] theorem listeners_elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    listeners (.elem ns tag attrs kids) = attrs.toList.filterMap fun | .on e h => some (e, h) | _ => none := rfl
@[simp] theorem listeners_text (s : String) : listeners (.text s : Html Msg) = [] := rfl

/-! The smart constructors, as the nodes and attributes they are. (`LeanUI.Html` does not expose
their bodies to other modules, so these are proved here, with `import all`.) -/
@[simp] theorem cls_eq (c : String) : (Attr.cls c : Attr Msg) = .attr "class" c := by exact rfl
@[simp] theorem classes_eq (cs : List (String × Bool)) :
    (Attr.classes cs : Attr Msg) =
      .attr "class" (" ".intercalate (cs.filterMap fun (c, b) => if b then some c else none)) := by exact rfl
@[simp] theorem id_eq (i : String) : (Attr.id i : Attr Msg) = .attr "id" i := by exact rfl
@[simp] theorem value_eq (v : String) : (Attr.value v : Attr Msg) = .prop "value" (.str v) := by exact rfl
@[simp] theorem checked_eq (b : Bool) : (Attr.checked b : Attr Msg) = .prop "checked" (.bool b) := by exact rfl
@[simp] theorem onClick_eq (m : Msg) : Attr.onClick m = .on "click" { decode := fun _ => some m } := by exact rfl
@[simp] theorem onDblClick_eq (m : Msg) : Attr.onDblClick m = .on "dblclick" { decode := fun _ => some m } := by exact rfl
@[simp] theorem onInput_eq (f : String → Msg) :
    Attr.onInput f = .on "input" { payload := .value, decode := fun s => some (f s) } := by exact rfl
@[simp] theorem onChange_eq (f : String → Msg) :
    Attr.onChange f = .on "change" { payload := .value, decode := fun s => some (f s) } := by exact rfl
@[simp] theorem onCheck_eq (f : Bool → Msg) :
    Attr.onCheck f = .on "change" { payload := .checked, decode := fun s => some (f (s == "true")) } := by exact rfl
@[simp] theorem onBlur_eq (m : Msg) : Attr.onBlur m = .on "focusout" { decode := fun _ => some m } := by exact rfl
@[simp] theorem onKeyDown_eq (f : String → Option Msg) :
    Attr.onKeyDown f = .on "keydown" { payload := .key, decode := f } := by exact rfl
@[simp] theorem text_eq (s : String) : (LeanUI.text s : Html Msg) = .text s := by exact rfl
@[simp] theorem el_eq (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    LeanUI.el tag attrs kids = .elem .html tag attrs kids := by exact rfl
@[simp] theorem keyedLazy_eq {α : Type} [ToDep α] (k : String) (deps : α) (r : Unit → Html Msg) :
    keyedLazy k deps r = .lazy (some k) (toDep deps) r := by exact rfl
@[simp] theorem lazy_eq {α : Type} [ToDep α] (deps : α) (r : Unit → Html Msg) :
    LeanUI.lazy deps r = .lazy none (toDep deps) r := by exact rfl
@[simp] theorem memo_eq {α : Type} [ToDep α] (a : α) (f : α → Html Msg) :
    memo a f = .lazy none (toDep a) fun _ => f a := by exact rfl
@[simp] theorem keyedMemo_eq {α : Type} [ToDep α] (k : String) (a : α) (f : α → Html Msg) :
    keyedMemo k a f = .lazy (some k) (toDep a) fun _ => f a := by exact rfl

theorem flatMap_nil_fun {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

/-- A child that JSX's `if={c}` adds: `if c then xs.push a else xs`. -/
theorem forall_mem_ite_push {α : Type} {c : Prop} [Decidable c] {xs : Array α} {a : α} {P : α → Prop} :
    (∀ k ∈ (if c then xs.push a else xs), P k) ↔ (∀ k ∈ xs, P k) ∧ (c → P a) := by
  by_cases h : c <;> simp [h]
  constructor
  · intro H; exact ⟨fun k hk => H k (.inl hk), H a (.inr rfl)⟩
  · rintro ⟨H1, H2⟩ k (hk | rfl)
    · exact H1 k hk
    · exact H2

theorem forall_mem_ite {α : Type} {c : Prop} [Decidable c] {xs ys : Array α} {P : α → Prop} :
    (∀ k ∈ (if c then xs else ys), P k) ↔ (c → ∀ k ∈ xs, P k) ∧ (¬ c → ∀ k ∈ ys, P k) := by
  by_cases h : c <;> simp [h]

/-- An attribute that JSX adds conditionally (`disabled={c}`): membership in either branch. -/
theorem mem_ite {α : Type} {c : Prop} [Decidable c] {x : α} {xs ys : Array α} :
    x ∈ (if c then xs else ys) ↔ (c ∧ x ∈ xs) ∨ (¬ c ∧ x ∈ ys) := by
  by_cases h : c <;> simp [h]

theorem forall_mem_map {α β : Type} {f : α → β} {xs : Array α} {P : β → Prop} :
    (∀ k ∈ xs.map f, P k) ↔ ∀ a ∈ xs, P (f a) := by
  simp

theorem forall_mem_append {α : Type} {xs ys : Array α} {P : α → Prop} :
    (∀ k ∈ xs ++ ys, P k) ↔ (∀ k ∈ xs, P k) ∧ (∀ k ∈ ys, P k) := by
  simp [or_imp, forall_and]

theorem forall_mem_push {α : Type} {xs : Array α} {a : α} {P : α → Prop} :
    (∀ k ∈ xs.push a, P k) ↔ (∀ k ∈ xs, P k) ∧ P a := by
  simp [or_imp, forall_and]

theorem forall_mem_range {n : Nat} {P : Nat → Prop} : (∀ k ∈ Array.range n, P k) ↔ ∀ k < n, P k := by
  simp

/-- `Fires` on a concrete element, without its children (so `simp` does not walk them again). -/
theorem fires_elem {ns : Ns} {tag : String} {attrs : Array (Attr Msg)} {kids : Array (Html Msg)}
    {event payload : String} {msg : Msg} :
    Fires (.elem ns tag attrs kids) event payload msg ↔
      ∃ h, (attrs.findSomeRev? fun | .on e h => if e == event then some h else none | _ => none) = some h ∧
        h.decode payload = some msg := Iff.rfl

/-! Attributes that JSX adds conditionally (`disabled={c}`) make the attribute array an `if`. -/
theorem reverse_ite {α : Type} {c : Prop} [Decidable c] {xs ys : Array α} :
    (if c then xs else ys).reverse = if c then xs.reverse else ys.reverse := by
  split <;> rfl
theorem findSome?_ite {α β : Type} {c : Prop} [Decidable c] {f : α → Option β} {xs ys : Array α} :
    (if c then xs else ys).findSome? f = if c then xs.findSome? f else ys.findSome? f := by
  split <;> rfl

/-- Walk a view: turn a statement about every node of a view into one about each node the view
can build, and simplify those. The lemmas marked `↓` are tried before `simp` looks inside a term:
the array lemmas before a membership is unfolded, and the readers of a node (`attr?`, `on?`,
`Fires`) before its children are visited, since a node carries its whole subtree. For the same
reason a conclusion that reads the node's subtree (`texts e`) should be walked as an opaque
predicate and instantiated afterwards (`Roster.Screen.grid_toggle`). -/
macro "screen_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +contextual [forall_nodes_elem, isVoid_eq, ↓forall_mem_map, ↓forall_mem_append, ↓forall_mem_push,
      ↓forall_mem_ite_push, ↓forall_mem_ite, ↓forall_mem_range, ↓attr?_elem, ↓on?_elem, ↓fires_elem,
      reverse_ite, findSome?_ite, Array.findSome?_append, mem_ite, or_imp, forall_and, $ls,*])

end LeanUI.Screen

/-! # Merge-step probe: do the two finalists compose?

`LeanUI.Screen` above is the screen spike's semantics of an `Html` value, verbatim. Below, one
statement that needs both spikes: the Together sheet, on every tab, after every schedule. -/
@[expose] public section
namespace Together.Screen
open LeanUI LeanUI.Screen LeanUI.Sync Together Together.Seats Together.Proofs

theorem cap0 : Seats.cap 0 = 1 := by decide
theorem cap1 : Seats.cap 1 = 2 := by decide
theorem cap2 : Seats.cap 2 = 2 := by decide
theorem cap3 : Seats.cap 3 = 3 := by decide

/-- A row whose shift is within its seats carries no class `over`, on any of its nodes. -/
theorem shiftRow_never_over (name : Local) (st : Status) (s : State) (k : Nat) (label : String) (cap : Nat)
    (h : (taken k s).length ≤ cap) :
    ∀ e ∈ nodes (shiftRow name st s k label cap), attr? "class" e ≠ some "over" := by
  unfold shiftRow
  screen_simp []
  refine ⟨?_, ?_⟩
  · have : ¬ cap < (taken k s).length := by omega
    simp [this]
  · split
    · screen_simp []
    · split <;> screen_simp []

/-- On a valid sheet, no node of the page carries the class `over`. -/
theorem view_never_over (name : Local) (s : State) (st : Status) (h : Ok s) :
    ∀ e ∈ nodes (view name s st), attr? "class" e ≠ some "over" := by
  have h0 := h.2 0; have h1 := h.2 1; have h2 := h.2 2; have h3 := h.2 3
  rw [cap0] at h0; rw [cap1] at h1; rw [cap2] at h2; rw [cap3] at h3
  have r0 := shiftRow_never_over name st s 0 "Door, 18:00" 1 h0
  have r1 := shiftRow_never_over name st s 1 "Bar, 18:00" 2 h1
  have r2 := shiftRow_never_over name st s 2 "Bar, 21:00" 2 h2
  have r3 := shiftRow_never_over name st s 3 "Clean-up, 23:00" 3 h3
  unfold view
  screen_simp [Seats.shifts, List.zipIdx]
  exact ⟨r0, r1, r2, r3⟩

/-- **Every screen, as the page each tab builds.** After any schedule of clicks, deliveries
(late, repeated, reordered, never) and replies (stale, overlapping, repeated), whatever is typed
in the name field and whatever the connection status: in the `Html` value tab `i` builds, its
unconfirmed changes included, no node carries the class `over` (the row marker for a shift with
more people than seats). Needs both spikes: `Sync.Sys.screen_inv` (through `screen_ok`) and the
screen semantics. -/
theorem screen_never_over (evs : List (Ev String)) (i : Nat) (name : Local) (st : Status) :
    ∀ e ∈ nodes (view name (((Sys.run wire (Sys.init wire) evs).clients i).view wire) st),
      attr? "class" e ≠ some "over" :=
  view_never_over name _ st (screen_ok evs i)

/-- info: 'Together.Screen.screen_never_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms screen_never_over

/-! ## What the screen offers -/

/-- The claim about one node: if a click on it takes a seat in shift `k'` and it is not disabled,
then it sits in the row of shift `k' = k`, that shift has a free seat on this tab's sheet, the
visitor holds no seat there yet, the tab has joined and a name is typed. -/
def TakeOk (name : Local) (st : Status) (s : State) (k cap : Nat) (payload : String) (k' : Nat) (e : Html Msg) : Prop :=
  Fires e "click" payload (.ui (.take k')) → attr? "disabled" e = none →
    k' = k ∧ (taken k s).length < cap ∧ me name ∉ s.seats.map (·.2) ∧ st.id.isSome = true ∧ (me name).isEmpty = false

theorem shiftRow_take (name : Local) (st : Status) (s : State) (k : Nat) (label : String) (cap : Nat)
    (payload : String) (k' : Nat) :
    ∀ e ∈ nodes (shiftRow name st s k label cap), TakeOk name st s k cap payload k' e := by
  unfold shiftRow
  screen_simp []
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals try (simp [TakeOk, Fires]; done)
  split
  · screen_simp []
    refine ⟨?_, ?_⟩ <;> simp [TakeOk, Fires]
  · next hmine =>
    screen_simp []
    refine ⟨?_, ?_⟩
    · unfold TakeOk
      split
      · -- the button is disabled: nothing is claimed
        intro _ hd
        simp [attr?, Array.findSomeRev?_eq_findSome?_reverse] at hd
      · next hc =>
        intro hf _
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, List.length_map] at hc
        obtain ⟨⟨⟨hfull, hhas⟩, hid⟩, hname⟩ := hc
        simp [Fires, Array.findSomeRev?_eq_findSome?_reverse] at hf
        refine ⟨hf.symm, by omega, by simpa using hhas, ?_, hname⟩
        cases h : st.id <;> simp_all
    · simp [TakeOk, Fires]

/-- The same claim with the shift's own number of seats (`Seats.cap`), for a node anywhere on the page. -/
def Offer (name : Local) (st : Status) (s : State) (payload : String) (k' : Nat) (e : Html Msg) : Prop :=
  Fires e "click" payload (.ui (.take k')) → attr? "disabled" e = none →
    (taken k' s).length < Seats.cap k' ∧ me name ∉ s.seats.map (·.2) ∧ st.id.isSome = true ∧ (me name).isEmpty = false

theorem row_offer (name : Local) (st : Status) (s : State) (k : Nat) (label : String) (cap : Nat)
    (hcap : Seats.cap k = cap) (payload : String) (k' : Nat) :
    ∀ e ∈ nodes (shiftRow name st s k label cap), Offer name st s payload k' e := by
  intro e he hf hd
  obtain ⟨rfl, h1, h2, h3, h4⟩ := shiftRow_take name st s k label cap payload k' e he hf hd
  exact ⟨by rw [hcap]; exact h1, h2, h3, h4⟩

/-- **What the page offers.** For every sheet a tab can show, every name typed and every
connection status: a click that the page turns into "take a seat in shift `k'`" comes only from a
button that is not disabled when, on this tab's own sheet, shift `k'` has a free seat, the visitor
holds no seat, the tab has joined and a name is typed. (About the `Html` value; whether the seat
is then granted is decided by the log: `Together.Proofs.take_full_noop`.) -/
theorem view_take_offered (name : Local) (s : State) (st : Status) (payload : String) (k' : Nat) :
    ∀ e ∈ nodes (view name s st), Offer name st s payload k' e := by
  have r0 := row_offer name st s 0 "Door, 18:00" 1 cap0 payload k'
  have r1 := row_offer name st s 1 "Bar, 18:00" 2 cap1 payload k'
  have r2 := row_offer name st s 2 "Bar, 21:00" 2 cap2 payload k'
  have r3 := row_offer name st s 3 "Clean-up, 23:00" 3 cap3 payload k'
  unfold view
  screen_simp [Seats.shifts, List.zipIdx]
  and_intros
  all_goals first | assumption | (simp [Offer, Fires, Array.findSomeRev?_eq_findSome?_reverse]; done)

/-- info: 'Together.Screen.view_take_offered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms view_take_offered

/-! ## The statements have teeth (evaluated, not proved) -/

def st1 : Status := { id := some 1, online := true, lost := false, long := false, seen := 0, pending := 0, syncs := 0, replays := 0, errors := 0 }

/-- A sheet that breaks the rule (two people at the one Door seat) *is* drawn with the class
`over`: `screen_never_over` is not true of every sheet, only of those a tab can reach. -/
def badSheet : State := { seats := [(0, "ann"), (0, "bob")] }
/-- info: true -/
#guard_msgs in #eval (nodes (view "cy" badSheet st1)).any (attr? "class" · == some "over")

/-- On the empty sheet, with a name typed and the tab joined, the four "Take a seat" buttons are
on the page, not disabled, and a click on button `k` decodes to `take k`: `view_take_offered` is
not vacuous. -/
def offersTake (k : Nat) : Bool :=
  (byId s!"take-{k}" (view "cy" {} st1)).any fun e =>
    (attr? "disabled" e).isNone &&
      match (on? "click" e).bind (·.decode "") with
      | some (.ui (.take k')) => k' == k
      | _ => false
/-- info: [true, true, true, true] -/
#guard_msgs in #eval (List.range 4).map offersTake

/-- With the Door taken, its button is disabled for someone else; `ann`'s own row offers Leave. -/
def doorTaken : State := { seats := [(0, "ann")] }
/-- info: (true, [none]) -/
#guard_msgs in #eval ((byId "take-0" (view "cy" doorTaken st1)).all fun e => (attr? "disabled" e).isSome,
  (byId "leave-0" (view "ann" doorTaken st1)).map (attr? "disabled"))

end Together.Screen

/-! # The per-screen rule under any network behaviour (same text as AnyNetwork.lean) -/
@[expose] public section
namespace LeanUI.Sync
variable {σ μ L ι : Type}

/-- The confirmed state is a run from `init` over some list of log strings. -/
def Model.Good (wire : Machine σ String) (m : Model σ L) : Prop :=
  ∃ ss : List String, m.client.confirmed = wire.run wire.init ss

theorem request_client (m : Model σ L) : (request (ι := ι) m).1.client = m.client := by
  unfold request; split; · rfl
  split; · rfl
  split <;> rfl

theorem poll_client (m : Model σ L) : (poll (ι := ι) m).1.client = m.client := by
  unfold poll; split <;> rfl

theorem kick_client (m : Model σ L) : (kick (ι := ι) m).1.client = m.client := by
  simp [kick, poll_client, request_client]

theorem act_confirmed (c : Client σ String) (x : String) : (c.act x).1.confirmed = c.confirmed := rfl

theorem foldl_act_confirmed {α : Type} (f : α → String) (xs : List α) (c : Client σ String) :
    (xs.foldl (fun c x => (c.act (f x)).1) c).confirmed = c.confirmed := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, ih, act_confirmed]

/-- Whatever a reply contains, the confirmed state moves by running the machine over some strings. -/
theorem receive_confirmed (wire : Machine σ String) (c : Client σ String) (start : Nat) (ops : List (Op String)) :
    ∃ extra : List String, (c.receive wire start ops).confirmed = wire.run c.confirmed extra := by
  unfold Client.receive
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], rfl⟩

theorem Model.Good.receive {wire : Machine σ String} {m : Model σ L} (h : m.Good wire) (start : Nat) (ops : List (Op String))
    (m' : Model σ L) (hm : m'.client = m.client.receive wire start ops) : m'.Good wire := by
  obtain ⟨ss, hss⟩ := h
  obtain ⟨extra, he⟩ := receive_confirmed wire m.client start ops
  exact ⟨ss ++ extra, by rw [hm, he, hss, Machine.run_append]⟩

theorem Model.Good.of_client {wire : Machine σ String} {m m' : Model σ L} (h : m.Good wire) (hc : m'.client = m.client) :
    m'.Good wire := by
  obtain ⟨ss, hss⟩ := h; exact ⟨ss, by rw [hc, hss]⟩

/-- A reply of any status and body keeps the invariant. -/
theorem applyReply_good (wire : Machine σ String) (r : Response) (m m' : Model σ L) (h : m.Good wire)
    (hr : applyReply wire r m = some m') : m'.Good wire := by
  unfold applyReply at hr
  split at hr
  · cases hr; exact h
  · split at hr
    · cases hr; exact h.of_client rfl
    · split at hr
      · cases hr
      · split at hr
        · cases hr; exact h.of_client rfl
        · cases hr; exact h.receive _ _ _ rfl

/-- **One step of the real program keeps the invariant**, whatever the message: a UI event, a
tick, or a response with any status and any body. -/
theorem Shared.step_good (app : Shared σ μ L ι) (x : Msg ι) (m : Model σ L) (h : m.Good app.wire) :
    (app.step x m).1.Good app.wire := by
  cases x with
  | ui u =>
    simp only [Shared.step]
    split
    · exact h.of_client rfl
    · refine Model.Good.of_client (m := { m with loc := _, client := _ }) ?_ (request_client _)
      obtain ⟨ss, hss⟩ := h
      exact ⟨ss, by rw [foldl_act_confirmed]; exact hss⟩
  | tick => exact h.of_client (kick_client _)
  | online b => exact Model.Good.of_client (m := { m with online := b }) (h.of_client rfl) (kick_client _)
  | joined r =>
    simp only [Shared.step]
    split
    · refine Model.Good.of_client (m := { m with busy := false, joined := true, epoch := _, client := Client.new app.wire _ }) ?_ (kick_client _)
      exact ⟨[], rfl⟩
    · exact h.of_client rfl
  | synced r =>
    simp only [Shared.step]
    split
    · exact h.of_client rfl
    · next m' hm' =>
      have hg := applyReply_good app.wire r _ m' (h.of_client (m' := { m with busy := false }) rfl) hm'
      split
      · exact hg
      · exact hg.of_client (request_client _)
  | polled r =>
    simp only [Shared.step]
    split
    · exact h.of_client rfl
    · next m' hm' =>
      have hg := applyReply_good app.wire r _ m' (h.of_client (m' := { m with polling := false }) rfl) hm'
      exact hg.of_client (poll_client _)

/-- The program's model after any list of its messages. -/
def Shared.after (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) : Model σ L :=
  msgs.foldl (fun m x => (app.program.update x m).1) (app.program.init flags).1

theorem Shared.after_good (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    (app.after flags msgs).Good app.wire := by
  unfold Shared.after
  suffices ∀ m : Model σ L, m.Good app.wire → (msgs.foldl (fun m x => (app.program.update x m).1) m).Good app.wire from
    this _ (Model.Good.of_client (m := { loc := app.initLocal flags, client := Client.new app.wire 0, long := flags == "long" })
      ⟨[], rfl⟩ (request_client _))
  induction msgs with
  | nil => intro m h; exact h
  | cons x xs ih => intro m h; exact ih _ (app.step_good x m h)

/-- **Every screen of the real program is a replay**, under any network behaviour: what the
program shows is the machine run from `init` over some list of strings. -/
theorem Shared.shown_is_run (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    ∃ ss : List String, (app.after flags msgs).client.view app.wire = app.wire.run app.wire.init ss := by
  obtain ⟨ss, hss⟩ := app.after_good flags msgs
  exact ⟨ss ++ (app.after flags msgs).client.pending, by rw [Client.view, hss, Machine.run_append]⟩

end LeanUI.Sync

namespace Together.Proofs
open LeanUI.Sync Together Together.Seats

/-- **The sheet the Together program shows is valid after every list of its messages**: clicks,
ticks, and HTTP responses of any status and any body, in any order. No assumption about the
server, about other tabs or about identity. -/
theorem program_ok (flags : String) (msgs : List Together.Msg) :
    Ok ((Together.app.after flags msgs).client.view wire) := by
  obtain ⟨ss, hss⟩ := Together.app.shown_is_run flags msgs
  have : Together.app.wire = wire := rfl
  rw [this] at hss
  rw [hss]; exact wire_ok ss

/-- info: 'Together.Proofs.program_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_ok

end Together.Proofs

/-! # Both together: the page the real program builds -/
@[expose] public section
namespace Together.Screen
open LeanUI LeanUI.Screen LeanUI.Sync Together Together.Seats Together.Proofs

/-- **The page the real program builds never marks a row over capacity**, after every list of its
messages: clicks, ticks, and HTTP responses of any status and any body, in any order. A statement
about `Together.program` (the `Program` that would ship, glue included) and the `Html` value its
`view` returns; no assumption about the server, other tabs or identity. -/
theorem program_never_over (flags : String) (msgs : List Together.Msg) :
    ∀ e ∈ nodes (Together.program.view (Together.app.after flags msgs)), attr? "class" e ≠ some "over" :=
  view_never_over _ _ _ (program_ok flags msgs)

/-- info: 'Together.Screen.program_never_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_never_over

/-! ## Not vacuous (evaluated, not proved) -/

def shown (msgs : List Together.Msg) : String :=
  ((Together.app.after "" msgs).client.view Seats.wire).render

/-- The tab joins, a name is typed, the Door is taken: shown at once (optimistically). -/
def honest : List Together.Msg :=
  [.joined { ok := true, status := 200, body := "1 5" }, .ui (.name "ann"), .ui (.take 0)]
/-- info: "0: ann; 1: ; 2: ; 3: " -/
#guard_msgs in #eval shown honest

/-- Then a reply that no honest server would send: three people take the one Door seat, under ids
that do not exist, and none of the entries is the tab's own op. The sheet stays valid: the first
taker has the seat, and the tab's own pending take does nothing. -/
def lying : List Together.Msg :=
  honest ++ [.synced { ok := true, status := 200, body := "5 0\n9 0 t 0 bob\n9 1 t 0 eve\n9 2 t 0 mallory" }]
/-- info: "0: bob; 1: ; 2: ; 3: " -/
#guard_msgs in #eval shown lying

-- A reply that is not a reply at all changes nothing.
/-- info: "0: ann; 1: ; 2: ; 3: " -/
#guard_msgs in #eval shown (honest ++ [.synced { ok := true, status := 200, body := "<html>502 Bad Gateway</html>" }])

end Together.Screen

open LeanUI LeanUI.Sync in
#check @Shared.shown_is_run
open LeanUI LeanUI.Sync in
#check @Shared.step_good
#check @Together.Proofs.program_ok
#check @Together.Screen.program_never_over
#check @Together.Screen.screen_never_over
#check @Together.Screen.view_take_offered
#print axioms LeanUI.Sync.Shared.shown_is_run
#print axioms Together.Proofs.program_ok
#print axioms Together.Screen.program_never_over
#print axioms Together.Screen.screen_never_over
#print axioms Together.Screen.view_take_offered
