import Algorithms.SC.AdaptiveDraw

/-! A repeatedly invoked deterministic transducer with adaptive uniform draws.
A response is either the final output or a threshold and continuation. The next
input prefixes the continuation with the sampled integer in a binary frame. -/
namespace SantaClaus
noncomputable section

/-- A stretch of execution whose transitions ignore random symbols. -/
inductive DriverPath {N : RandomMachine} : Config N → Config N → ℕ → Prop where
  | refl {c : Config N} {n} : DriverPath c c n
  | step {c c' u : Config N} {n} (hc : c.state ≠ none) (he : ∀ b, advance c b = c')
      (h : DriverPath c' u n) : DriverPath c u (n+1)

theorem DriverPath.mono {N : RandomMachine} {c u : Config N} {n m : ℕ}
    (h : DriverPath c u n) (hle : n ≤ m) : DriverPath c u m := by
  induction h generalizing m with
  | refl => exact .refl
  | step h he _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step h he (ih (by omega))

-- uses: DriverPath.mono
theorem DriverPath.trans {N : RandomMachine} {c u v : Config N} {n m : ℕ}
    (h : DriverPath c u n) (g : DriverPath u v m) : DriverPath c v (m+n) := by
  induction h with
  | refl => exact g.mono (Nat.le_add_right _ _)
  | step h he _ ih => exact .step h he (ih g)

def driverFinish (w : Word) : Word := w.reverse ++ [true]
def driverAsk (d : ℕ) (tail : Word) : Word :=
  tail ++ (frame (natBits (d-1))).reverse ++ [false]
def driverReply (j : ℕ) (tail : Word) : Word := frame (natBits j) ++ tail

inductive DriverPhase (n : ℕ) where
  | run (q : Fin n)
  | clear
  | dispatch
  | emit
  | width
  | digits
  | load
  | answer
  | wipe
  | restore
  | close
  deriving DecidableEq, Fintype

abbrev Work (M : Machine) := Fin (M.extra + 1)
abbrev BufferStack (M : Machine) := Work M ⊕ Bool

def bufferValues {α : Type} {M : Machine} (s : Work M → α) (buf cnt : α) : BufferStack M → α
  | .inl k => s k
  | .inr false => buf
  | .inr true => cnt

def wordActions {M : Machine} (s : Work M → StackAction) (buf cnt threshold ans : StackAction) :
    ControlStack (BufferStack M) → StackAction
  | .inl k => bufferValues (M:=M) s buf cnt k
  | .inr false => threshold
  | .inr true => ans

def inputAction {M : Machine} (a : StackAction) (i : Work M) : StackAction :=
  if i = 0 then a else .keep

def bufferPush : Option Bool → StackAction
  | none => .keep
  | some y => .push y

def wordController (M : Machine) : DrawController (DriverPhase M.states) (BufferStack M) where
  asks q := decide (q = .answer)
  program := {
    start := .run M.start
    input := .inl (.inl 0)
    step := fun q top =>
      let main := fun i => top (.inl (.inl i))
      let buf := top (.inl (.inr false))
      let cnt := top (.inl (.inr true))
      let threshold := top (.inr false)
      let ans := top (.inr true)
      let act := wordActions (M:=M)
      let input := inputAction (M:=M)
      let keep := fun _ : Work M => StackAction.keep
      let idle := fun a : Option (DriverPhase M.states) =>
        (a, fun _ : ControlStack (BufferStack M) => StackAction.keep, (none : Option Bool))
      match q with
      | .run u =>
        let a := M.step u main ()
        (some (match a.1 with | some v => .run v | none => .clear),
          act a.2.1 (bufferPush a.2.2) .keep .keep .keep, none)
      | .clear =>
        if ∀ i, main i = none then idle (some .dispatch)
        else (some .clear, act (fun _ => .pop) .keep .keep .keep .keep, none)
      | .dispatch =>
        (some (if buf = some true then .emit else .width), act keep .pop .keep .keep .keep, none)
      | .emit =>
        match buf with
        | some b => (some .emit, act keep .pop .keep .keep .keep, some b)
        | none => idle none
      | .width =>
        if buf = some true then (some .width, act keep .pop (.push true) .keep .keep, none)
        else (some .digits, act keep .pop .keep .keep .keep, none)
      | .digits =>
        if cnt = none then idle (some .load)
        else (some .digits, act keep .pop .pop (bufferPush buf) .keep, none)
      | .load =>
        if buf = none then idle (some .answer)
        else (some .load, act (input (bufferPush buf)) .pop .keep .keep .keep, none)
      | .answer => idle (some .wipe)
      | .wipe =>
        if threshold = none then idle (some .restore)
        else (some .wipe, act keep .keep .keep .pop .keep, none)
      | .restore =>
        if ans = none then (some .close, act (input (.push false)) .keep .keep .keep .keep, none)
        else (some .restore, act (input (bufferPush ans)) .keep (.push true) .keep .pop, none)
      | .close =>
        if cnt = none then idle (some (.run M.start))
        else (some .close, act (input (.push true)) .keep .pop .keep .keep, none) }

def loadedWord (M : Machine) (x : Word) (k : Work M) : Word := if k = 0 then x else []
def emptyWork (M : Machine) : Work M → Word := fun _ => []

def workConfig (M : Machine) (q : Option (DriverPhase M.states)) (s : Work M → Word)
    (buf cnt threshold ans out : Word) : Config (wordController M).machine :=
  (wordController M).ready q
    (driverRegisters (bufferValues (M:=M) s buf cnt) threshold ans) out

def startWord (M : Machine) (x : Word) :=
  workConfig M (some (.run M.start)) (loadedWord M x) [] [] [] [] []

def workRun (M : Machine) (c : Config M) :=
  workConfig M (some (match c.state with | some q => .run q | none => .clear))
    c.workStacks c.revOut [] [] [] []

def savedWord (M : Machine) (tail : Word) :=
  bufferValues (M:=M) (loadedWord M tail) [] []

def dispatchWord (M : Machine) (buf : Word) :=
  workConfig M (some .dispatch) (emptyWork M) buf [] [] [] []

def finishedWord (M : Machine) (w : Word) :=
  workConfig M none (emptyWork M) [] [] [] [] w.reverse

-- uses: DrawController.start
theorem startWord_eq (M : Machine) (x : Word) :
    execute (wordController M).machine x [] = startWord M x := by
  rw [DrawController.start, startWord, workConfig]
  apply congrArg (fun s => (wordController M).ready (some (.run M.start)) s [])
  funext k
  rcases k with (i|(_|_))|(_|_) <;> simp [wordController, driverRegisters, bufferValues, loadedWord]

-- uses: DrawController.continue_step
theorem workRun_step (M : Machine) (c : Config M) (hc : c.state ≠ none) (b : Bool) :
    advance (workRun M c) b = workRun M (advance c ()) := by
  rcases c with ⟨_|q,s,r⟩
  · contradiction
  unfold workRun
  cases he : M.step q (fun i => (s i).head?) () with
  | mk q' a =>
    rcases a with ⟨ops,bit⟩
    simp only [advance, he]
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues, he,
        Option.toList_none, List.nil_append]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> cases bit <;> rfl
    · intro a ha
      cases q' <;> cases ha <;> rfl

-- uses: workRun_step advance_of_halted
theorem workRun_path (M : Machine) (c : Config M) (n : ℕ) :
    DriverPath (workRun M c) (workRun M ((List.replicate n ()).foldl advance c)) n := by
  induction n generalizing c with
  | zero => exact .refl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    by_cases h : c.state = none
    · have he (k : ℕ) : (List.replicate k ()).foldl advance c = c := by
        induction k with
        | zero => rfl
        | succ k hk => rw [List.replicate_succ, List.foldl_cons, advance_of_halted h, hk]
      rw [advance_of_halted h, he]
      exact .refl
    · exact .step (Option.some_ne_none _) (workRun_step M c h) (ih _)

theorem workStackLength (M : Machine) (x : Word) (n : ℕ) (i : Work M) :
    ((execute M x (List.replicate n ())).workStacks i).length ≤ x.length + n := by
  induction n with
  | zero =>
    simp only [execute, List.replicate_zero, List.foldl_nil]
    split <;> simp
  | succ n ih =>
    rw [List.replicate_succ', execute_append, List.foldl_cons, List.foldl_nil]
    let c := execute M x (List.replicate n ())
    change (c.workStacks i).length ≤ x.length + n at ih
    change ((advance c ()).workStacks i).length ≤ _
    unfold advance
    cases h : c.state with
    | none => exact ih.trans (by omega)
    | some q =>
      change ((M.step q (fun k => (c.workStacks k).head?) ()).2.1 i |>.apply (c.workStacks i)).length ≤ _
      cases (M.step q (fun k => (c.workStacks k).head?) ()).2.1 i <;>
        simp [StackAction.apply] <;> omega

-- uses: DrawController.continue_step
theorem clearWork (M : Machine) (s : Work M → Word) (w : Word) (k : ℕ)
    (h : ∀ i, (s i).length ≤ k) :
    DriverPath (workConfig M (some .clear) s w [] [] [] []) (dispatchWord M w) (k+1) := by
  have he (buf : Word) (t : ℕ) : DriverPath
      (workConfig M (some .clear) (emptyWork M) buf [] [] [] []) (dispatchWord M buf) (t+1) := by
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · simp [FiniteProgram.transition, wordController, emptyWork, driverRegisters,
        bufferValues, StackAction.apply]
      funext k
      rcases k with (i|(_|_))|(_|_) <;> rfl
    · rintro a ⟨⟩
      rfl
  induction k generalizing s with
  | zero =>
    have hz : s = emptyWork M := by
      funext i
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h i))
    rw [hz]
    exact he _ _
  | succ k ih =>
    by_cases hz : ∀ i, (s i).head? = none
    · have hs : s = emptyWork M := funext fun i => List.head?_eq_none_iff.mp (hz i)
      rw [hs]
      exact he _ _
    refine .step (Option.some_ne_none _) ?_ (ih (fun i => (s i).tail) (fun i => ?_))
    · intro b
      apply DrawController.continue_step
      · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
          ite_eq_right hz, Option.toList_none, List.nil_append]
        congr 2
        funext k
        rcases k with (i|(_|_))|(_|_) <;> rfl
      · rintro a ⟨⟩
        rfl
    · rw [List.length_tail]
      exact Nat.sub_le_iff_le_add.mpr (h i)

-- uses: workRun_path workStackLength clearWork DriverPath.trans
theorem dispatch_path (M : Machine) (x y : Word) (n : ℕ)
    (hs : (execute M x (List.replicate n ())).state = none)
    (ho : (execute M x (List.replicate n ())).revOut.reverse = y) :
    DriverPath (startWord M x) (dispatchWord M y.reverse) (x.length + n + 1 + n) := by
  let c := execute M x (List.replicate n ())
  have he : startWord M x = workRun M (execute M x []) := by
    unfold startWord workRun execute
    simp only [List.foldl_nil]
    congr 1
    funext i
    simp only [loadedWord, Fin.ext_iff, Fin.val_zero]
  have h₁ : DriverPath (startWord M x) (workRun M c) n := by
    rw [he]
    exact workRun_path M (execute M x []) n
  have h₂ : workRun M c =
      workConfig M (some .clear) c.workStacks y.reverse [] [] [] [] := by
    unfold workRun c
    rw [hs, ← ho, List.reverse_reverse]
  rw [h₂] at h₁
  exact h₁.trans (clearWork M c.workStacks y.reverse (x.length + n) (workStackLength M x n))

-- uses: DrawController.continue_step
theorem emitWord (M : Machine) (w r : Word) :
    DriverPath (workConfig M (some .emit) (emptyWork M) w [] [] [] r)
      (finishedWord M (r.reverse ++ w)) (w.length + 1) := by
  induction w generalizing r with
  | nil =>
    simp only [finishedWord, List.append_nil, List.reverse_reverse]
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · rfl
    · simp
  | cons u w ih =>
    have h := ih (u :: r)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    refine .step (Option.some_ne_none _) ?_ h
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> rfl
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step emitWord
theorem finish_path (M : Machine) (y : Word) :
    DriverPath (dispatchWord M (driverFinish y).reverse) (finishedWord M y) (y.length + 2) := by
  have h := emitWord M y []
  simp only [List.reverse_nil,List.nil_append] at h
  simp only [driverFinish, List.reverse_append, List.reverse_reverse, List.reverse_singleton,
    List.singleton_append]
  refine .step (Option.some_ne_none _) ?_ h
  intro b
  apply DrawController.continue_step
  · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
      List.head?_cons, ↓reduceIte]
    congr 2
    funext k
    rcases k with (i|(_|_))|(_|_) <;> rfl
  · rintro a ⟨⟩
    rfl

-- uses: DrawController.continue_step DrawController.call_step
theorem loadWord (M : Machine) (buf x : Word) (d : ℕ) :
    DriverPath (workConfig M (some .load) (loadedWord M x) buf [] (drawInput d) [] [])
      ((wordController M).call .answer (savedWord M (buf.reverse ++ x)) [] d) (buf.length + 1) := by
  induction buf generalizing x with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.call_step
    · rfl
    · rfl
  | cons u buf ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine .step (Option.some_ne_none _) ?_ (ih (u :: x))
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, reduceCtorEq, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> try rfl
      by_cases hi : i = 0 <;> simp [wordActions, driverRegisters, bufferValues, inputAction,
        loadedWord, hi, bufferPush, StackAction.apply]
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step
theorem readDigits (M : Machine) (bits buf x : Word) :
    DriverPath (workConfig M (some .digits) (emptyWork M) (bits ++ buf)
      (List.replicate bits.length true) x [] [])
      (workConfig M (some .load) (emptyWork M) buf [] (bits.reverse ++ x) [] [])
      (bits.length + 1) := by
  induction bits generalizing x with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.nil_append, List.reverse_nil]
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · rfl
    · rintro a ⟨⟩
      rfl
  | cons u bits ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc]
    refine .step (Option.some_ne_none _) ?_ (ih (u :: x))
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, reduceCtorEq, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> rfl
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step
theorem readWidth (M : Machine) (n : ℕ) (buf cnt : Word) :
    DriverPath (workConfig M (some .width) (emptyWork M)
      (List.replicate n true ++ false :: buf) cnt [] [] [])
      (workConfig M (some .digits) (emptyWork M) buf (List.replicate n true ++ cnt) [] [] [])
      (n+1) := by
  induction n generalizing cnt with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> rfl
    · rintro a ⟨⟩
      rfl
  | succ n ih =>
    have hr : List.replicate (n+1) true ++ cnt = List.replicate n true ++ true :: cnt := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [hr, List.replicate_succ, List.cons_append]
    refine .step (Option.some_ne_none _) ?_ (ih (true :: cnt))
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> rfl
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step readWidth readDigits loadWord DriverPath.trans drawWidth
theorem ask_path (M : Machine) {d : ℕ} (hd : 0 < d) (tail : Word) :
    DriverPath (dispatchWord M (driverAsk d tail).reverse)
      ((wordController M).call .answer (savedWord M tail) [] d)
      (tail.length + 2 * Nat.clog 2 d + 4) := by
  let z := natBits (d-1)
  have hz : z.length = Nat.clog 2 d := by simpa [drawInput, z] using drawWidth hd
  have he : emptyWork M = loadedWord M [] := by funext i; simp [emptyWork,loadedWord]
  have h₁ := readWidth M z.length (z ++ tail.reverse) []
  have h₂ := readDigits M z tail.reverse []
  have h₃ := loadWord M tail.reverse [] d
  simp only [List.append_nil] at h₁ h₂
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil, ← he] at h₃
  have h := (h₁.trans h₂).trans h₃
  have ha : (driverAsk d tail).reverse =
      false :: (List.replicate z.length true ++ false :: (z ++ tail.reverse)) := by
    simp [driverAsk, frame, z]
  rw [ha, show tail.length + 2 * Nat.clog 2 d + 4 =
      tail.length + 1 + (z.length + 1 + (z.length + 1)) + 1 by omega]
  refine .step (Option.some_ne_none _) ?_ h
  intro b
  apply DrawController.continue_step
  · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
      List.head?_cons, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    congr 2
    funext k
    rcases k with (i|(_|_))|(_|_) <;> rfl
  · rintro a ⟨⟩
    rfl

-- uses: DrawController.continue_step
theorem wipeWord (M : Machine) (tail threshold ans : Word) :
    DriverPath (workConfig M (some .wipe) (loadedWord M tail) [] [] threshold ans [])
      (workConfig M (some .restore) (loadedWord M tail) [] [] [] ans [])
      (threshold.length + 1) := by
  induction threshold with
  | nil =>
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · rfl
    · rintro a ⟨⟩
      rfl
  | cons u threshold ih =>
    refine .step (Option.some_ne_none _) ?_ ih
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, reduceCtorEq, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> rfl
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step
theorem restoreWord (M : Machine) (tail cnt ans : Word) :
    DriverPath (workConfig M (some .restore) (loadedWord M tail) [] cnt [] ans [])
      (workConfig M (some .close) (loadedWord M (false :: (ans.reverse ++ tail))) []
        (List.replicate ans.length true ++ cnt) [] [] [])
      (ans.length + 1) := by
  induction ans generalizing tail cnt with
  | nil =>
    simp only [List.length_nil, List.replicate_zero, List.nil_append, List.reverse_nil]
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_nil, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> try rfl
      by_cases hi : i = 0 <;> simp [wordActions, driverRegisters, bufferValues, inputAction,
        loadedWord, hi, StackAction.apply]
    · rintro a ⟨⟩
      rfl
  | cons u ans ih =>
    simp only [List.reverse_cons, List.append_assoc, List.length_cons, List.replicate_succ']
    refine .step (Option.some_ne_none _) ?_ (ih (u :: tail) (true :: cnt))
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, reduceCtorEq, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> try rfl
      by_cases hi : i = 0 <;> simp [wordActions, driverRegisters, bufferValues, inputAction,
        loadedWord, hi, bufferPush, StackAction.apply]
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step
theorem closeWord (M : Machine) (tail : Word) (n : ℕ) :
    DriverPath (workConfig M (some .close) (loadedWord M tail) [] (List.replicate n true) [] [] [])
      (startWord M (List.replicate n true ++ tail)) (n+1) := by
  induction n generalizing tail with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    refine .step (Option.some_ne_none _) ?_ .refl
    intro b
    apply DrawController.continue_step
    · rfl
    · rintro a ⟨⟩
      rfl
  | succ n ih =>
    have hr : List.replicate (n+1) true ++ tail = List.replicate n true ++ true :: tail := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [hr, List.replicate_succ]
    refine .step (Option.some_ne_none _) ?_ (ih (true :: tail))
    intro b
    apply DrawController.continue_step
    · simp only [FiniteProgram.transition, wordController, driverRegisters, bufferValues,
        List.head?_cons, reduceCtorEq, ↓reduceIte]
      congr 2
      funext k
      rcases k with (i|(_|_))|(_|_) <;> try rfl
      by_cases hi : i = 0 <;> simp [wordActions, driverRegisters, bufferValues, inputAction,
        loadedWord, hi, StackAction.apply]
    · rintro a ⟨⟩
      rfl

-- uses: DrawController.continue_step wipeWord restoreWord closeWord DriverPath.trans drawWidth
theorem reply_path (M : Machine) {d : ℕ} (hd : 0 < d) (j : ℕ) (tail : Word) :
    DriverPath ((wordController M).returned .answer (savedWord M tail) [] d j)
      (startWord M (driverReply j tail)) (Nat.clog 2 d + 2*(natBits j).length + 4) := by
  let z := natBits j
  have h₁ := wipeWord M tail (drawInput d) z.reverse
  have h₂ := restoreWord M tail [] z.reverse
  have h₃ := closeWord M (false :: (z ++ tail)) z.length
  simp only [drawWidth hd] at h₁
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at h₂
  have h := (h₁.trans h₂).trans h₃
  have he : driverReply j tail = List.replicate z.length true ++ false :: (z ++ tail) := by
    simp [driverReply, frame, z]
  rw [he, show Nat.clog 2 d + 2*(natBits j).length + 4 =
    z.length + 1 + (z.length + 1 + (Nat.clog 2 d + 1)) + 1 by unfold z; omega]
  refine .step (Option.some_ne_none _) ?_ h
  intro b
  apply DrawController.continue_step
  · rfl
  · rintro a ⟨⟩
    rfl

end
end SantaClaus
