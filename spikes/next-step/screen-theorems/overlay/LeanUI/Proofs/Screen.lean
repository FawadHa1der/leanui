module
public import LeanUI.Html
import all LeanUI.Html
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
