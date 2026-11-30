module
public import LeanUI.Render
public import LeanUI.Proofs.Escape
public import LeanUI.Proofs.RenderSpec
public import LeanUI.Proofs.Tokenizer
/-!
# The server-rendering round trip at the token level (SPIKE)

`tokenize_render`: for every view that is `Ok`, the specification tokenizer
(`LeanUI.Proofs.Tokenizer`) reads `Html.render v` as exactly the tokens `toks v`, which are the
view's own: one start tag per element with the attributes `Render` writes, one character token per
character of each text, one end tag per non-void element, and the two comment markers. `toks v`
never contains `Tok.bad`, so the rendering stays inside the modelled fragment.

So, in this model, no text and no attribute value of an `Ok` view can open or close a tag,
start a comment or add an attribute.
-/
namespace LeanUI.Proofs.Ssr
open LeanUI LeanUI.Proofs.Escape LeanUI.Proofs.RenderSpec LeanUI.Proofs.Tokenizer
variable {Msg : Type}

@[expose] public section

/-! ## Runs of the machine -/

/-- From `st`, consuming `cs` ends in `st'` having emitted `out`. -/
def Run (st : St) (cs : List Char) (st' : St) (out : List Tok) : Prop := steps st cs = (st', out)

theorem steps_append (st : St) (xs ys : List Char) :
    steps st (xs ++ ys) = ((steps (steps st xs).1 ys).1, (steps st xs).2 ++ (steps (steps st xs).1 ys).2) := by
  induction xs generalizing st with
  | nil => simp [steps]
  | cons c cs ih => simp [steps, ih, List.append_assoc]

theorem Run.nil (st : St) : Run st [] st [] := rfl

theorem Run.append {st st1 st2 : St} {xs ys : List Char} {o1 o2 : List Tok}
    (h1 : Run st xs st1 o1) (h2 : Run st1 ys st2 o2) : Run st (xs ++ ys) st2 (o1 ++ o2) := by
  unfold Run at *
  rw [steps_append, h1]
  simp [h2]

theorem Run.one {st st1 : St} {c : Char} {o : List Tok} (h : step st c = (st1, o)) : Run st [c] st1 o := by
  unfold Run; simp [steps, h]

theorem Run.cons {st st1 st2 : St} {c : Char} {cs : List Char} {o1 o2 : List Tok}
    (h1 : step st c = (st1, o1)) (h2 : Run st1 cs st2 o2) : Run st (c :: cs) st2 (o1 ++ o2) :=
  Run.append (Run.one h1) h2

/-- `Run` with the output up to a provable equality (to avoid `[] ++ _` bookkeeping). -/
theorem Run.out {st st1 : St} {cs : List Char} {o o' : List Tok} (h : Run st cs st1 o) (e : o = o') :
    Run st cs st1 o' := e ▸ h

/-! ## Text and attribute values -/

theorem run_escChar_data (c : Char) (hc : c ≠ '\x00') : Run .data (escChar false c) .data [.char c] := by
  unfold escChar
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · rename_i h; simp at h
  split
  · subst_vars; rfl
  · rename_i h1 h2 h3 h4 h5
    exact Run.one (by simp [step, h1, h2, hc, h5])

theorem run_text (l : List Char) (h : ∀ c ∈ l, c ≠ '\x00') :
    Run .data (l.flatMap (escChar false)) .data (l.map .char) := by
  induction l with
  | nil => exact Run.nil _
  | cons c cs ih =>
    exact Run.append (run_escChar_data c (h c (List.mem_cons_self ..)))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem run_escChar_attr (nm : List Char) (as : Attrs) (n acc : List Char) (c : Char) (hc : c ≠ '\x00') :
    Run (.attrValue nm as n acc) (escChar true c) (.attrValue nm as n (acc ++ [c])) [] := by
  unfold escChar
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · rename_i h; obtain ⟨_, rfl⟩ := h; rfl
  split
  · subst_vars; rfl
  · rename_i h1 h2 h3 h4 h5
    exact Run.one (by simp_all [step])

theorem run_value (nm : List Char) (as : Attrs) (n acc l : List Char) (h : ∀ c ∈ l, c ≠ '\x00') :
    Run (.attrValue nm as n acc) (l.flatMap (escChar true)) (.attrValue nm as n (acc ++ l)) [] := by
  induction l generalizing acc with
  | nil => simpa using Run.nil _
  | cons c cs ih =>
    have := Run.append (run_escChar_attr nm as n acc c (h c (List.mem_cons_self ..)))
      (ih (acc ++ [c]) fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [List.append_assoc] using this

/-! ## Names -/

/-- ASCII-lowercased, as the tokenizer stores names. -/
def lower (s : String) : List Char := s.toList.map Char.toLower

/-- The check a tag name needs: an ASCII letter, then no white space, `/`, `>`, NUL or CR. -/
def tagOk (tag : String) : Bool :=
  match tag.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all tagChar

/-- The check an attribute name needs: not empty, and no white space, `/`, `>`, `=`, NUL, CR,
quote or `<`. -/
def attrNameOk (n : String) : Bool :=
  match n.toList with
  | [] => false
  | c :: cs => attrNameChar c && cs.all attrNameChar

theorem run_tagName (acc l : List Char) (h : ∀ x ∈ l, tagChar x = true) :
    Run (.tagName acc) l (.tagName (acc ++ l.map Char.toLower)) [] := by
  induction l generalizing acc with
  | nil => simpa using Run.nil _
  | cons c cs ih =>
    have h1 : step (.tagName acc) c = (.tagName (acc ++ [c.toLower]), []) := by
      simp [step, h c (List.mem_cons_self ..)]
    have := Run.cons h1 (ih (acc ++ [c.toLower]) fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [List.append_assoc] using this

theorem run_endTagName (acc l : List Char) (h : ∀ x ∈ l, tagChar x = true) :
    Run (.endTagName acc) l (.endTagName (acc ++ l.map Char.toLower)) [] := by
  induction l generalizing acc with
  | nil => simpa using Run.nil _
  | cons c cs ih =>
    have h1 : step (.endTagName acc) c = (.endTagName (acc ++ [c.toLower]), []) := by
      simp [step, h c (List.mem_cons_self ..)]
    have := Run.cons h1 (ih (acc ++ [c.toLower]) fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [List.append_assoc] using this

theorem run_attrName (nm : List Char) (as : Attrs) (acc l : List Char) (h : ∀ x ∈ l, attrNameChar x = true) :
    Run (.attrName nm as acc) l (.attrName nm as (acc ++ l.map Char.toLower)) [] := by
  induction l generalizing acc with
  | nil => simpa using Run.nil _
  | cons c cs ih =>
    have h1 : step (.attrName nm as acc) c = (.attrName nm as (acc ++ [c.toLower]), []) := by
      simp [step, h c (List.mem_cons_self ..)]
    have := Run.cons h1 (ih (acc ++ [c.toLower]) fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [List.append_assoc] using this

theorem isAlpha_ne (c : Char) (h : c.isAlpha = true) : c ≠ '!' ∧ c ≠ '/' := by
  constructor <;> (rintro rfl; revert h; decide)

/-- `<tag` up to the end of the name. -/
theorem run_openTag (tag : String) (h : tagOk tag = true) :
    Run .data ('<' :: tag.toList) (.tagName (lower tag)) [] := by
  unfold tagOk at h; unfold lower
  generalize tag.toList = l at h ⊢
  cases l with
  | nil => simp at h
  | cons c cs =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h1 : step .tagOpen c = (.tagName [c.toLower], []) := by
      simp [step, h.1, (isAlpha_ne c h.1).1, (isAlpha_ne c h.1).2]
    have := Run.cons (c := '<') (st := .data) (st1 := .tagOpen) (o1 := []) rfl (Run.cons h1 (run_tagName [c.toLower] cs h.2))
    simpa using this

/-- `</tag>`. -/
theorem run_closeTag (tag : String) (h : tagOk tag = true) :
    Run .data ('<' :: '/' :: tag.toList ++ ['>']) .data [.close (lower tag)] := by
  unfold tagOk at h; unfold lower
  generalize tag.toList = l at h ⊢
  cases l with
  | nil => simp at h
  | cons c cs =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h1 : step .endTagOpen c = (.endTagName [c.toLower], []) := by simp [step, h.1]
    have h2 : step (.endTagName ([c.toLower] ++ cs.map Char.toLower)) '>' =
        (.data, [.close ([c.toLower] ++ cs.map Char.toLower)]) := rfl
    have := Run.cons (c := '<') (st := .data) (st1 := .tagOpen) (o1 := []) rfl
      (Run.cons (c := '/') (st1 := .endTagOpen) (o1 := []) rfl
        (Run.cons h1 ((run_endTagName [c.toLower] cs h.2).append (Run.one h2))))
    simpa using this

/-! ## Attributes -/

/-- The states in which a start tag `nm` has finished the attributes `as` and nothing else. -/
def Ready (nm : List Char) (as : Attrs) (st : St) : Prop :=
  (st = .tagName nm ∧ as = []) ∨ st = .afterAttrValue nm as ∨
    ∃ as0 n, st = .attrName nm as0 n ∧ n ∉ as0.map Prod.fst ∧ as = as0 ++ [(n, [])]

theorem Ready.space {nm : List Char} {as : Attrs} {st : St} (h : Ready nm as st) :
    step st ' ' = (.beforeAttrName nm as, []) := by
  rcases h with ⟨rfl, rfl⟩ | rfl | ⟨as0, n, rfl, hn, rfl⟩
  · rfl
  · rfl
  · have h1 : attrNameChar ' ' = false := by decide
    have h2 : isWs ' ' = true := by decide
    simp [step, h1, h2, hn]

theorem Ready.gt {nm : List Char} {as : Attrs} {st : St} (h : Ready nm as st) :
    step st '>' = emitStart nm as := by
  rcases h with ⟨rfl, rfl⟩ | rfl | ⟨as0, n, rfl, hn, rfl⟩
  · rfl
  · rfl
  · have h1 : attrNameChar '>' = false := by decide
    have h2 : isWs '>' = false := by decide
    simp [step, h1, h2, hn]

def _root_.LeanUI.Proofs.RenderSpec.AUnit.tok : AUnit → List Char × List Char
  | .quoted n v => (lower n, v.toList)
  | .bare n => (lower n, [])
  | .num n x => (lower n, (toString x).toList)

/-- A character `Render` may write into a quoted value without escaping it. -/
def plainValueChar (c : Char) : Bool := !(c = '"' ∨ c = '&' ∨ c = '\x00' ∨ c = '\r')

/-- An attribute the theorem covers: a checked name and a value without NUL. For a numeric
property `Render` writes `toString x` **without escaping**, and `Float`'s `toString` is opaque to
the kernel, so the condition is on what it printed (it can be checked at run time, not proved). -/
def _root_.LeanUI.Proofs.RenderSpec.AUnit.Ok : AUnit → Prop
  | .quoted n v => attrNameOk n = true ∧ ∀ c ∈ v.toList, c ≠ '\x00'
  | .bare n => attrNameOk n = true
  | .num n x => attrNameOk n = true ∧ ∀ c ∈ (toString x).toList, plainValueChar c = true

theorem run_plainValue (nm : List Char) (as : Attrs) (n acc l : List Char) (h : ∀ c ∈ l, plainValueChar c = true) :
    Run (.attrValue nm as n acc) l (.attrValue nm as n (acc ++ l)) [] := by
  induction l generalizing acc with
  | nil => simpa using Run.nil _
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    simp only [plainValueChar, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hc
    have hs : step (.attrValue nm as n acc) c = (.attrValue nm as n (acc ++ [c]), []) := by
      simp [step, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
    have := Run.cons hs (ih (acc ++ [c]) fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [List.append_assoc] using this

theorem run_name (nm : List Char) (as : Attrs) (n : String) (h : attrNameOk n = true) :
    Run (.beforeAttrName nm as) n.toList (.attrName nm as (lower n)) [] := by
  unfold attrNameOk at h; unfold lower
  generalize n.toList = l at h ⊢
  cases l with
  | nil => simp at h
  | cons c cs =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have h1 : step (.beforeAttrName nm as) c = (.attrName nm as [c.toLower], []) := by simp [step, h.1]
    simpa using Run.cons h1 (run_attrName nm as [c.toLower] cs h.2)

theorem run_unit (nm : List Char) (as : Attrs) (st : St) (u : AUnit) (hu : u.Ok)
    (hd : u.tok.1 ∉ as.map Prod.fst) (hr : Ready nm as st) :
    ∃ st', Run st u.chars st' [] ∧ Ready nm (as ++ [u.tok]) st' := by
  cases u with
  | quoted n v =>
    obtain ⟨hn, hv⟩ := hu
    refine ⟨.afterAttrValue nm (as ++ [(lower n, v.toList)]), ?_, .inr (.inl rfl)⟩
    have r1 := Run.one hr.space
    have r2 := run_name nm as n hn
    have h3 : step (.attrName nm as (lower n)) '=' = (.beforeAttrValue nm as (lower n), []) := by
      have h1 : attrNameChar '=' = false := by decide
      have hd' : lower n ∉ as.map Prod.fst := hd
      simp [step, h1, hd']
    have r3 : Run (.attrName nm as (lower n)) ['=', '"'] (.attrValue nm as (lower n) []) [] :=
      Run.cons h3 (Run.one rfl)
    have r4 := run_value nm as (lower n) [] v.toList hv
    have r5 : Run (.attrValue nm as (lower n) ([] ++ v.toList)) ['"']
        (.afterAttrValue nm (as ++ [(lower n, [] ++ v.toList)])) [] := Run.one rfl
    have := r1.append (r2.append (r3.append (r4.append r5)))
    simpa [AUnit.chars] using this
  | bare n =>
    refine ⟨.attrName nm as (lower n), ?_, .inr (.inr ⟨as, lower n, rfl, hd, rfl⟩)⟩
    have := (Run.one hr.space).append (run_name nm as n hu)
    simpa [AUnit.chars] using this
  | num n x =>
    obtain ⟨hn, hv⟩ := hu
    refine ⟨.afterAttrValue nm (as ++ [(lower n, (toString x).toList)]), ?_, .inr (.inl rfl)⟩
    have r1 := Run.one hr.space
    have r2 := run_name nm as n hn
    have h3 : step (.attrName nm as (lower n)) '=' = (.beforeAttrValue nm as (lower n), []) := by
      have h1 : attrNameChar '=' = false := by decide
      have hd' : lower n ∉ as.map Prod.fst := hd
      simp [step, h1, hd']
    have r3 : Run (.attrName nm as (lower n)) ['=', '"'] (.attrValue nm as (lower n) []) [] :=
      Run.cons h3 (Run.one rfl)
    have r4 := run_plainValue nm as (lower n) [] (toString x).toList hv
    have r5 : Run (.attrValue nm as (lower n) ([] ++ (toString x).toList)) ['"']
        (.afterAttrValue nm (as ++ [(lower n, [] ++ (toString x).toList)])) [] := Run.one rfl
    have := r1.append (r2.append (r3.append (r4.append r5)))
    simpa [AUnit.chars] using this

theorem run_units (nm : List Char) (us : List AUnit) : ∀ (as : Attrs) (st : St), (∀ u ∈ us, u.Ok) →
    (as.map Prod.fst ++ us.map (fun u => u.tok.1)).Nodup → Ready nm as st →
    ∃ st', Run st (us.flatMap AUnit.chars) st' [] ∧ Ready nm (as ++ us.map AUnit.tok) st' := by
  induction us with
  | nil => intro as st _ _ hr; exact ⟨st, Run.nil _, by simpa using hr⟩
  | cons u us ih =>
    intro as st hok hnd hr
    have hd : u.tok.1 ∉ as.map Prod.fst := fun hmem =>
      (List.nodup_append.mp hnd).2.2 _ hmem _ (List.mem_cons_self ..) rfl
    obtain ⟨st1, r1, hr1⟩ := run_unit nm as st u (hok u (List.mem_cons_self ..)) hd hr
    obtain ⟨st2, r2, hr2⟩ := ih (as ++ [u.tok]) st1 (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      (by simpa [List.append_assoc] using hnd) hr1
    exact ⟨st2, by simpa using r1.append r2, by simpa [List.append_assoc] using hr2⟩

/-! ## The tokens of a view -/

mutual
/-- The tokens a view stands for: its own nodes, in pre-order. -/
def toks : Html Msg → List Tok
  | .text s => if s = "" then [.comment ['t']] else s.toList.map .char
  | .lazy _ _ r => toks (r ())
  | .elem _ tag attrs kids =>
    .start (lower tag) ((units attrs).map AUnit.tok) ::
      (if isVoid tag then []
       else (if lfNeeded tag kids then [.char '\n'] else []) ++ toksArr kids ++ [.close (lower tag)])
termination_by structural v => v
def toksArr : Array (Html Msg) → List Tok
  | ⟨l⟩ => toksList false l
termination_by structural a => a
/-- `prev`: the previous sibling is a text (then a text is preceded by the `<!--|-->` marker). -/
def toksList (prev : Bool) : List (Html Msg) → List Tok
  | [] => []
  | k :: ks => (if prev && isText k.force then [.comment ['|']] else []) ++ toks k ++ toksList (isText k.force) ks
termination_by structural l => l
end

/-- The views the theorem covers. -/
inductive Ok : Html Msg → Prop where
  /-- A text without NUL (the HTML parser drops or replaces NUL). -/
  | text (s : String) (h : ∀ c ∈ s.toList, c ≠ '\x00') : Ok (.text s)
  | «lazy» (k : Option String) (d : Dep) (r : Unit → Html Msg) (h : Ok (r ())) : Ok (.lazy k d r)
  /-- An element with a checked tag name that is not a raw-text element, attributes that are
  `AUnit.Ok` with distinct lowercased names, and (unless void) children that are `Ok`. -/
  | elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg))
      (htag : tagOk tag = true) (hraw : lower tag ∉ rawTextNames)
      (hattrs : ∀ u ∈ units attrs, u.Ok) (hdup : ((units attrs).map (fun u => u.tok.1)).Nodup)
      (hkids : isVoid tag = false → ∀ k ∈ kids, Ok k) : Ok (.elem ns tag attrs kids)

theorem run_kids (l : List (Html Msg)) (ih : ∀ k ∈ l, Run .data k.render.toList .data (toks k)) (prev : Bool) :
    Run .data (kidsChars prev (l.map Html.force)) .data (toksList prev l) := by
  induction l generalizing prev with
  | nil => exact Run.nil _
  | cons k ks ihl =>
    simp only [List.map_cons, kidsChars, toksList, render_force]
    refine Run.append (Run.append ?_ (ih k (List.mem_cons_self ..)))
      (ihl (fun x hx => ih x (List.mem_cons_of_mem _ hx)) _)
    by_cases hc : (prev && isText k.force) = true
    · simp only [hc]; rfl
    · simp only [hc]; exact Run.nil _

/-- The machine reads the rendering of an `Ok` view as the view's tokens, and is back between
tokens afterwards. -/
theorem run_render (v : Html Msg) (h : Ok v) : Run .data v.render.toList .data (toks v) := by
  induction h with
  | text s h =>
    rw [render_text, toks]
    by_cases hs : s = ""
    · simp only [hs]; rfl
    · simp only [hs]; exact run_text s.toList h
  | «lazy» k d r h ih => rw [render_lazy, toks]; exact ih
  | elem ns tag attrs kids htag hraw hattrs hdup hkids ih =>
    rw [render_elem, toks]
    obtain ⟨st1, r1, hr1⟩ := run_units (lower tag) (units attrs) [] (.tagName (lower tag)) hattrs
      (by simpa using hdup) (.inl ⟨rfl, rfl⟩)
    have r0 := run_openTag tag htag
    have h2 : step st1 '>' = (.data, [.start (lower tag) ((units attrs).map AUnit.tok)]) := by
      rw [hr1.gt]; simp [emitStart, hraw]
    have rest : Run .data
        (if isVoid tag then []
         else (if lfNeeded tag kids then ['\n'] else []) ++ kidsChars false (kids.map Html.force).toList
            ++ '<' :: '/' :: tag.toList ++ ['>']) .data
        (if isVoid tag then []
         else (if lfNeeded tag kids then [.char '\n'] else []) ++ toksArr kids ++ [.close (lower tag)]) := by
      by_cases hv : isVoid tag = true
      · simp only [hv]; exact Run.nil _
      · simp only [hv]
        have hlf : Run .data (if lfNeeded tag kids then ['\n'] else []) .data
            (if lfNeeded tag kids then [.char '\n'] else []) := by
          by_cases hl : lfNeeded tag kids = true
          · simp only [hl]; rfl
          · simp only [hl]; exact Run.nil _
        have hk := run_kids kids.toList (fun k hk => ih (by simpa using hv) k (by simpa using hk)) false
        have hc := run_closeTag tag htag
        have : toksArr kids = toksList false kids.toList := by cases kids; rfl
        rw [this, Array.toList_map]
        simpa [List.append_assoc] using (hlf.append hk).append hc
    have := r0.append (r1.append (Run.cons h2 rest))
    simpa [List.append_assoc] using this

/-- **The round trip at the token level.** For every `Ok` view, the specification tokenizer reads
the server rendering as exactly the view's own tokens. -/
theorem tokenize_render (v : Html Msg) (h : Ok v) : tokenize v.render.toList = toks v := by
  have := run_render v h
  unfold Run at this
  simp [tokenize, this, eof]

/-- The tokens of a view never include `bad`: with `tokenize_render`, the rendering of an `Ok`
view stays inside the modelled fragment of the tokenizer. -/
theorem toks_no_bad (v : Html Msg) : Tok.bad ∉ toks v := by
  induction v using toks.induct (motive_2 := fun a => Tok.bad ∉ toksArr a)
    (motive_3 := fun prev l => Tok.bad ∉ toksList prev l) with
  | case1 => simp [toks]
  | case2 s hs => simp [toks, hs]
  | case3 k d r ih => rw [toks]; exact ih
  | case4 ns tag attrs kids ih =>
    rw [toks]
    by_cases hv : isVoid tag = true
    · simp [hv]
    · by_cases hl : lfNeeded tag kids = true <;> simp [hv, hl, ih]
  | case5 l ih => rw [toksArr]; exact ih
  | case6 prev => simp [toksList]
  | case7 prev k ks ih1 ih2 =>
    rw [toksList]
    by_cases hc : (prev && isText k.force) = true <;> simp [hc, ih1, ih2]

theorem tokenize_render_no_bad (v : Html Msg) (h : Ok v) : Tok.bad ∉ tokenize v.render.toList := by
  rw [tokenize_render v h]; exact toks_no_bad v

/-- The number of start tags the tokenizer sees in a text's rendering is zero: text cannot
create an element. -/
theorem text_creates_no_tag (s : String) (h : ∀ c ∈ s.toList, c ≠ '\x00') (name : List Char) (attrs : Attrs) :
    Tok.start name attrs ∉ tokenize (Html.text s : Html Msg).render.toList := by
  rw [tokenize_render _ (.text s h), toks]; split <;> simp

end

/-- info: 'LeanUI.Proofs.Ssr.tokenize_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tokenize_render
/-- info: 'LeanUI.Proofs.Ssr.text_creates_no_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms text_creates_no_tag
/-- info: 'LeanUI.Proofs.Ssr.tokenize_render_no_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tokenize_render_no_bad

end LeanUI.Proofs.Ssr
