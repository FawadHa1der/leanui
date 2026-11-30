import TodoMVC
import TodoMVCProofs
open LeanUI

/-! Probe: a deploy as a theorem. V1 is the real `TodoMVC.step`; V2 adds a `priority` to every todo and
a message to set it. `up` carries a V1 state into V2; the theorem says V2 behaves exactly like V1 on
everything a V1 page (or a V1 event log, or V1 storage) can send. -/
namespace TodoV2
open TodoMVC (Filter router)

structure Todo where
  id : Nat
  title : String
  completed : Bool
  priority : Nat := 0

structure Model where
  todos : Array Todo := #[]
  nextId : Nat := 1
  field : String := ""
  editing : Option Nat := none
  draft : String := ""
  filter : Filter := .all

inductive Msg where
  | old (m : TodoMVC.Msg)
  | setPriority (id p : Nat)

def modify (i : Nat) (f : Todo → Todo) (ts : Array Todo) : Array Todo :=
  ts.map fun t => if t.id == i then f t else t
def remove (i : Nat) (ts : Array Todo) : Array Todo := ts.filter (·.id != i)
def renumberFrom (k : Nat) : List Todo → List Todo
  | [] => []
  | t :: ts => { t with id := k } :: renumberFrom (k + 1) ts
def renumber (ts : Array Todo) : Array Todo := (renumberFrom 1 ts.toList).toArray
def addTodo (m : Model) : Model :=
  let title := m.field.trimAscii.toString
  if title.isEmpty then { m with field := "" }
  else { m with todos := m.todos.push { id := m.nextId, title, completed := false }, nextId := m.nextId + 1, field := "" }
def commitEdit (m : Model) : Model :=
  match m.editing with
  | none => m
  | some i =>
    let title := m.draft.trimAscii.toString
    let todos := if title.isEmpty then remove i m.todos else modify i (fun t => { t with title }) m.todos
    { m with todos, editing := none, draft := "" }

def up (t : TodoMVC.Todo) : Todo := { id := t.id, title := t.title, completed := t.completed }
def upM (m : TodoMVC.Model) : Model :=
  { todos := m.todos.map up, nextId := m.nextId, field := m.field, editing := m.editing, draft := m.draft, filter := m.filter }

/-- V2 reads V1's storage through V1's decoder (the JSON layer is `partial`, so nothing can be proved
about a new decoder: reusing the old one is the only way to get a theorem today). -/
def load (json : Option String) (m : Model) : Model :=
  let todos := renumber ((TodoMVC.decodeStored json).map up ++ m.todos)
  { m with todos, nextId := todos.size + 1, editing := none, draft := "" }

def step : Msg → Model → Model
  | .setPriority i p, m => { m with todos := modify i (fun t => { t with priority := p }) m.todos }
  | .old (.field s), m => { m with field := s }
  | .old (.newKey k), m => if k == "Enter" then addTodo m else m
  | .old (.toggle i b), m => { m with todos := modify i (fun t => { t with completed := b }) m.todos }
  | .old (.toggleAll b), m => { m with todos := m.todos.map fun t => { t with completed := b } }
  | .old (.destroy i), m => { m with todos := remove i m.todos, editing := if m.editing == some i then none else m.editing }
  | .old (.edit i), m => match m.todos.find? (·.id == i) with
    | some t => { m with editing := some i, draft := t.title }
    | none => m
  | .old (.draft s), m => { m with draft := s }
  | .old (.editKey k), m =>
    if k == "Enter" then commitEdit m
    else if k == "Escape" then { m with editing := none, draft := "" }
    else m
  | .old .commit, m => commitEdit m
  | .old .clearCompleted, m => { m with todos := m.todos.filter (!·.completed) }
  | .old (.urlChanged url), m => { m with filter := (router.parse url).getD .all }
  | .old (.loaded json), m => load json m

theorem renumberFrom_up (k : Nat) (l : List TodoMVC.Todo) :
    renumberFrom k (l.map up) = (TodoMVC.renumberFrom k l).map up := by
  induction l generalizing k with
  | nil => rfl
  | cons t ts ih => simp [renumberFrom, TodoMVC.renumberFrom, ih, up]

theorem filter_up (ts : Array TodoMVC.Todo) (p : Todo → Bool) :
    (ts.map up).filter p = (ts.filter (fun t => p (up t))).map up := by
  apply Array.ext'; simp [List.filter_map, Function.comp_def]

theorem modify_up (i : Nat) (f : TodoMVC.Todo → TodoMVC.Todo) (g : Todo → Todo) (ts : Array TodoMVC.Todo)
    (h : ∀ t, g (up t) = up (f t)) : modify i g (ts.map up) = (TodoMVC.modify i f ts).map up := by
  simp only [modify, TodoMVC.modify, Array.map_map]
  congr 1; funext t
  have hid : (up t).id = t.id := rfl
  by_cases hi : t.id = i <;> simp [hi, h, hid]

theorem commit_up (m : TodoMVC.Model) : commitEdit (upM m) = upM (TodoMVC.commitEdit m) := by
  unfold commitEdit TodoMVC.commitEdit
  cases he : m.editing with
  | none => simp [upM, he]
  | some i =>
    simp only [upM, he]
    split
    · simp only [remove, TodoMVC.remove]; rw [filter_up]; rfl
    · rw [modify_up i (fun t => { t with title := m.draft.trimAscii.toString }) _ _ (fun t => rfl)]

theorem load_up (json : Option String) (m : TodoMVC.Model) : load json (upM m) = upM (TodoMVC.load json m) := by
  simp [load, TodoMVC.load, upM, renumber, TodoMVC.renumber, ← List.map_append, renumberFrom_up]

/-- THE DEPLOY THEOREM: every V1 message does in V2 exactly what it did in V1. -/
theorem upgrade_step (msg : TodoMVC.Msg) (m : TodoMVC.Model) :
    step (.old msg) (upM m) = upM (TodoMVC.step msg m) := by
  cases msg with
  | field s => rfl
  | newKey k =>
    simp only [step, TodoMVC.step]; split
    · simp only [addTodo, TodoMVC.addTodo, upM]; split <;> simp_all [up]
    · rfl
  | toggle i b =>
    simp only [step, TodoMVC.step, upM]
    rw [modify_up i (fun t => { t with completed := b }) _ _ (fun t => rfl)]
  | toggleAll b => simp [step, TodoMVC.step, upM, up]
  | destroy i => simp only [step, TodoMVC.step, upM, remove, TodoMVC.remove]; rw [filter_up]; rfl
  | edit i =>
    simp only [step, TodoMVC.step, upM, Array.find?_map, Function.comp_def, up]
    cases m.todos.find? (·.id == i) <;> simp [up]
  | draft s => rfl
  | editKey k =>
    simp only [step, TodoMVC.step]
    split
    · exact commit_up m
    · split <;> rfl
  | commit => exact commit_up m
  | clearCompleted => simp only [step, TodoMVC.step, upM]; rw [filter_up]; rfl
  | urlChanged u => rfl
  | loaded json => exact load_up json m

/-- Whole histories: replaying a V1 event log under V2 gives the V1 state, carried over. -/
theorem upgrade_run (msgs : List TodoMVC.Msg) (m : TodoMVC.Model) :
    (msgs.map Msg.old).foldl (fun s x => step x s) (upM m) = upM (msgs.foldl (fun s x => TodoMVC.step x s) m) := by
  induction msgs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, upgrade_step, ih]

#print axioms upgrade_run
end TodoV2
