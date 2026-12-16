import Algorithms.SC.Tape
import Complexitylib.Models.TuringMachine.OutputBounds

/-! Compilation of binary multitape functions into finite stack programs.
Two linear passes load the raw bits. Each TM step takes one transition, since
the finite control stores every head symbol and all stacks move in parallel.
After halt, rewind only the output tape and emit up to the first blank. -/
noncomputable section
namespace SantaClaus
open Complexity
variable {n : ℕ}

private inductive Channel (n : ℕ) where
  | input
  | work (i : Fin n)
  | output
  deriving DecidableEq, Fintype

private inductive Control (tm : TM n) where
  | gather
  | load
  | active (q : tm.Q) (heads : Channel n → Γ)
  | drain
  deriving Fintype

private abbrev Wire (n : ℕ) := Bool ⊕ (Channel n × Track)
private abbrev Tick (tm : TM n) := Option (Control tm) × (Wire n → StackAction) × Option Bool
private abbrev Bank (n : ℕ) := Channel n → Ribbon
private abbrev Command (n : ℕ) := Channel n → Option Γ × Dir3

private def attach (x y : Word) (z : Bank n) : Wire n → Word
  | .inl false => x
  | .inl true => y
  | .inr (j,i) => (z j).bits i

private def heads (z : Bank n) : Channel n → Γ := fun i => (z i).focus

private def marks (s : Wire n → Word) : Wire n → Option Bool := fun i => (s i).head?

private def exposed (f : Wire n → Option Bool) (i : Channel n) : Track → Option Bool :=
  fun k => f (.inr (i,k))

private def initBank (x : Word) : Bank n
  | .input => Ribbon.load (x.map Γ.ofBool)
  | _ => Ribbon.load []

private def updateBank (z : Bank n) (a : Command n) : Bank n := fun i =>
  let b := match (a i).1 with
    | none => z i
    | some v => (z i).write v
  b.move (a i).2

private def tmCommand (w : Fin n → Γw) (o : Γw) (di : Dir3) (dw : Fin n → Dir3) (do' : Dir3) :
    Command n
  | .input => (none, di)
  | .work i => (some (w i).toΓ, dw i)
  | .output => (some o.toΓ, do')

private def rewind : Command n
  | .output => (none, .left)
  | _ => (none, .stay)

private def cycleTick (tm : TM n) (q' : tm.Q) (h : Channel n → Γ)
    (f : Wire n → Option Bool) (a : Command n) : Tick tm :=
  let b := fun i => match (a i).1 with
    | none => h i
    | some v => Ribbon.writable (exposed f i) (h i) v
  (some (.active q' fun i => Ribbon.next (exposed f i) (b i) (a i).2),
   fun
    | .inl _ => .keep
    | .inr (i,k) => Ribbon.op (exposed f i) (b i) (a i).2 k,
   none)

private def emitTick (tm : TM n) (b : Bool) : Tick tm :=
  (some .drain, fun
    | .inr (.output,true,_) => .pop
    | _ => .keep, some b)

private def simulation (tm : TM n) : FiniteProgram (Control tm) (Wire n) where
  start := .gather
  input := .inl false
  step
    | .gather, f =>
      match f (.inl false) with
      | none => (some .load, fun _ => .keep, none)
      | some b => (some .gather, fun
        | .inl false => .pop
        | .inl true => .push b
        | _ => .keep, none)
    | .load, f =>
      match f (.inl true) with
      | none => (some (.active tm.qstart fun _ => .start), fun _ => .keep, none)
      | some b => (some .load, fun
        | .inl true => .pop
        | .inr (.input,true,a) => .push (decide (Γ.ofBool b = a))
        | _ => .keep, none)
    | .active q h, f =>
      if q = tm.qhalt then
        if f (.inr (.output,false,.zero)) = none then
          (some .drain, fun _ => .keep, none)
        else cycleTick tm q h f rewind
      else
        let (q',w,o,di,dw,do') := tm.δ q (h .input) (fun i => h (.work i)) (h .output)
        cycleTick tm q' h f (tmCommand w o di dw do')
    | .drain, f =>
      match Ribbon.peek (exposed f .output) true with
      | .zero => emitTick tm false
      | .one => emitTick tm true
      | _ => (none, fun _ => .keep, none)

def fromTM (tm : TM n) : Machine := (simulation tm).compile

private def stepResult {tm : TM n} (a : Tick tm) (s : Wire n → Word) (r : Word) :
    Option (Control tm) × (Wire n → Word) × Word :=
  (a.1, fun i => (a.2.1 i).apply (s i), a.2.2.toList ++ r)

private def represents {Q : Type} (z : Bank n) (c : Cfg n Q) : Prop :=
  (z .input).rep c.input ∧ (∀ i, (z (.work i)).rep (c.work i)) ∧ (z .output).rep c.output

private def trackState (z : Bank n) : Wire n → Word := attach [] [] z

private def atPhase (tm : TM n) (q : Control tm) (z : Bank n) (r y : Word) (t : ℕ) : Prop :=
  (simulation tm).Done (some q) (trackState z) r y t

private def executing (tm : TM n) (q : tm.Q) (z : Bank n) (y : Word) (t : ℕ) : Prop :=
  atPhase tm (.active q (heads z)) z [] y t

private def prints (z : Ribbon) (y : Word) : Prop :=
  (∀ (i : ℕ) (h : i < y.length), z.right[i]?.getD .blank = Γ.ofBool (y[i]'h)) ∧
    z.right[y.length]?.getD .blank = .blank

private def popRight (z : Bank n) : Bank n
  | .output => {z .output with right := (z .output).right.tail}
  | i => z i

private def afterHalt (c : Tape) (y : Word) := y.length + 1 + 1 + c.head

private theorem writeTop (z : Ribbon) (a : Γ) :
    (z.write a).top = z.top := by
  funext i
  simp only [Ribbon.top, Ribbon.bits_write]

private theorem cycle_result (tm : TM n) (q : tm.Q) (a : Command n) (z : Bank n) :
    stepResult (cycleTick tm q (heads z) (marks (trackState z)) a) (trackState z) [] =
    (some (.active q (heads (updateBank z a))), trackState (updateBank z a), []) := by
  have htop (i : Channel n) : exposed (marks (trackState z)) i = (z i).top := rfl
  unfold stepResult cycleTick
  dsimp only
  apply Prod.ext
  · apply congrArg some
    apply congrArg (Control.active q)
    funext i
    simp only [htop, heads, updateBank]
    cases ha : (a i).1 with
    | none => exact Ribbon.next_eq _ _
    | some v =>
      simpa only [writeTop, Ribbon.writable_eq] using
        (Ribbon.next_eq ((z i).write v) (a i).2)
  · apply Prod.ext
    · funext k
      rcases k with b|⟨i,j⟩
      · cases b <;> rfl
      · simp only [htop, heads]
        simp only [trackState, attach, updateBank]
        cases ha : (a i).1 with
        | none => exact Ribbon.op_eq _ _ _
        | some v =>
          simpa only [writeTop, Ribbon.writable_eq, Ribbon.bits_write] using
            (Ribbon.op_eq ((z i).write v) (a i).2 j)
    · rfl

private theorem emit_result (tm : TM n) (b : Bool) (z : Bank n) (r : Word) :
    stepResult (emitTick tm b) (trackState z) r =
      (some .drain, trackState (popRight z), b :: r) := by
  refine Prod.ext rfl ?_
  refine Prod.ext ?_ rfl
  funext k
  rcases k with (_|_)|⟨_|i|_, ⟨_|_,g⟩⟩ <;> try rfl
  change (Ribbon.encode (z .output).right g).tail = Ribbon.encode (z .output).right.tail g
  cases (z .output).right <;> rfl

private theorem tick {tm : TM n} {q : Control tm} {s s' : Wire n → Word} {r r' y : Word}
    {t : ℕ} {q' : Option (Control tm)}
    (h : stepResult ((simulation tm).step q (marks s)) s r = (q', s', r'))
    (rest : (simulation tm).Done q' s' r' y t) :
    (simulation tm).Done (some q) s r y (t+1) := by
  apply FiniteProgram.Done.step
  change (simulation tm).transition q s r = (q', s', r') at h
  rw [h]
  exact rest

private theorem drain (tm : TM n) (z : Bank n) (r y : Word) (h : prints (z .output) y) :
    atPhase tm .drain z r (r.reverse ++ y) (y.length + 1) := by
  have peek (u : Bank n) : Ribbon.peek (exposed (marks (trackState u)) .output) true =
      (u .output).right[0]?.getD .blank := by
    rw [← List.head?_eq_getElem?]
    exact (u .output).peek_right
  induction y generalizing z r with
  | nil =>
    refine tick (q' := none) (s' := trackState z) (r' := r) ?_ (.halt (by simp))
    have hv : (z .output).right[0]?.getD .blank = .blank := h.2
    simp only [simulation, peek, hv]
    rfl
  | cons b y ih =>
    have hv : (z .output).right[0]?.getD .blank = Γ.ofBool b := h.1 0 (by simp)
    refine tick (q' := some .drain) (s' := trackState (popRight z)) (r' := b :: r) ?_ ?_
    · simp only [simulation, peek, hv]
      cases b <;> exact emit_result _ _ _ _
    · have hp : prints (popRight z .output) y := by
        constructor
        · intro i hi
          simp only [popRight, List.getElem?_tail]
          exact h.1 (i+1) (by simp [hi])
        · simpa only [popRight, List.getElem?_tail, List.length_cons] using h.2
      simpa [atPhase] using ih (popRight z) (b :: r) hp

private theorem rewind_done (tm : TM n) (z : Bank n) (t : Tape) (y : Word)
    (hr : (z .output).rep t) (hy : t.HasOutput y) :
    executing tm tm.qhalt z y (afterHalt t y) := by
  generalize hh : t.head = m
  unfold afterHalt
  rw [hh]
  induction m generalizing z t with
  | zero =>
    have he : (z .output).left = [] := List.length_eq_zero_iff.mp (hr.1.trans hh)
    have hf : marks (trackState z) (.inr (.output,false,.zero)) = none := by
      simp [marks, trackState, attach, Ribbon.bits, Ribbon.encode, he]
    have hp : prints (z .output) y := by
      have hc (i : ℕ) : (z .output).right[i]?.getD .blank = t.cells (i + 1) := by
        rw [hr.2.2.2, hh, zero_add, Nat.add_comm]
      exact ⟨fun i hi => (hc i).trans (hy.1 i hi), (hc y.length).trans hy.2⟩
    refine tick (q' := some .drain) (s' := trackState z) (r' := []) ?_ (drain tm z [] y hp)
    simp only [simulation, ↓reduceIte, hf]
    rfl
  | succ m ih =>
    have he : (z .output).left ≠ [] := by
      intro h
      have hl := hr.1
      rw [h, hh] at hl
      contradiction
    have hf : marks (trackState z) (.inr (.output,false,.zero)) ≠ none := by
      simp [marks, trackState, attach, Ribbon.bits, Ribbon.encode, he]
    have hx := ih (updateBank z rewind) (t.move .left) (Ribbon.rep_move hr .left)
      hy (by simp [Tape.move, hh])
    refine tick ?_ hx
    simp only [simulation, ↓reduceIte, hf]
    exact cycle_result _ _ _ _

private theorem run_steps (tm : TM n) {c d : Cfg n tm.Q} {m : ℕ} (z : Bank n) (y : Word)
    (hr : represents z c) (h : tm.reachesIn m c d) (halt : tm.halted d)
    (hy : d.output.HasOutput y) :
    executing tm c.state z y (afterHalt d.output y + m) := by
  induction h generalizing z with
  | zero =>
    change _ = tm.qhalt at halt
    rw [halt]
    exact rewind_done _ _ _ _ hr.2.2 hy
  | @step c c' m d hs _ ih =>
    have hq := TM.state_ne_qhalt_of_step hs
    obtain ⟨q', w, o, di, dw, do', hδ⟩ := show ∃ q' w o di dw do',
        tm.δ c.state c.input.read (fun i => (c.work i).read) c.output.read =
          (q', w, o, di, dw, do') from by
      cases tm.δ c.state c.input.read (fun i => (c.work i).read) c.output.read with
      | mk q' p =>
        rcases p with ⟨w,o,di,dw,do'⟩
        exact ⟨_,_,_,_,_,_,rfl⟩
    simp only [TM.step, hq, ite_false, hδ, Option.some.injEq] at hs
    subst c'
    have hi := hr.1.2.1
    have ho := hr.2.2.2.1
    have hw : (fun i => (z (.work i)).focus) = (fun i => (c.work i).read) :=
      funext fun i => (hr.2.1 i).2.1
    have hr' := ih (updateBank z (tmCommand w o di dw do')) (by
      exact ⟨Ribbon.rep_move hr.1 di,
        fun i => Ribbon.rep_move (Ribbon.rep_write (hr.2.1 i) (w i).toΓ) (dw i),
        Ribbon.rep_move (Ribbon.rep_write hr.2.2 o.toΓ) do'⟩) halt hy
    refine tick ?_ hr'
    have hδ' : tm.δ c.state (heads z .input) (fun i => heads z (.work i)) (heads z .output) =
        (q', w, o, di, dw, do') := by
      unfold heads
      rw [hi, hw, ho, hδ]
    simp only [simulation, hq, ite_false, hδ']
    exact cycle_result _ _ _ _

private theorem load_phase (tm : TM n) (x a y : Word) (t : ℕ)
    (h : executing tm tm.qstart (initBank (x.reverse ++ a)) y t) :
    (simulation tm).Done (some .load) (attach [] x (initBank a)) [] y (t+1+x.length) := by
  induction x generalizing a with
  | nil =>
    refine tick ?_ h
    have hs : heads (initBank (n := n) a) = fun _ => .start := by
      funext i
      cases i <;> rfl
    change stepResult (some (.active tm.qstart fun _ => .start), fun _ => .keep, none)
      (attach [] [] (initBank a)) [] =
      (some (.active tm.qstart (heads (initBank a))), trackState (initBank a), [])
    rw [hs]
    rfl
  | cons b x ih =>
    have hx := ih (b :: a) (by simpa using h)
    refine tick ?_ hx
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    rcases i with (_|_)|⟨_|j|_, ⟨_|_,k⟩⟩ <;> rfl

private theorem gather_phase (tm : TM n) (x a y : Word) (t : ℕ)
    (h : (simulation tm).Done (some .load) (attach [] (x.reverse ++ a) (initBank [])) [] y t) :
    (simulation tm).Done (some .gather) (attach x a (initBank [])) [] y (t+1+x.length) := by
  induction x generalizing a with
  | nil =>
    refine tick ?_ h
    rfl
  | cons b x ih =>
    have hx := ih (b :: a) (by simpa using h)
    refine tick ?_ hx
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    rcases i with (_|_)|_ <;> rfl

theorem runs_fromTM {tm : TM n} {x y : Word} {t : ℕ} {endCfg : Cfg n tm.Q}
    (h : tm.reachesIn t (tm.initCfg x) endCfg) (halt : tm.halted endCfg)
    (output : endCfg.output.HasOutput y) :
    Runs (fromTM tm) x y ((2 * x.length + 3 * t + 4 : ℕ) : ℝ) := by
  have hi : represents (initBank x) (tm.initCfg x) :=
    ⟨Ribbon.load_rep _, fun _ => Ribbon.load_rep _, Ribbon.load_rep _⟩
  have main := run_steps tm _ y hi h halt output
  let r := afterHalt endCfg.output y + t
  have load := load_phase tm x.reverse [] y r (by simpa using main)
  have gather := gather_phase tm x [] y (r + 1 + x.length) (by simpa using load)
  have hs : (fun i => if i = (simulation tm).input then x else []) =
      attach (n := n) x [] (initBank []) := by
    funext i
    rcases i with (_|_)|⟨_|_|_,⟨_|_,_⟩⟩ <;> simp [simulation, attach, initBank,
      Ribbon.bits, Ribbon.encode, Ribbon.load]
  apply Runs.mono (t := ((r + 1 + x.length + 1 + x.length : ℕ) : ℝ))
  · apply (simulation tm).runs
    rw [hs]
    exact gather
  · have hhead : endCfg.output.head ≤ 0 + t := tm.output_head_reachesIn_bound h
    have hlen := TM.output_length_le_of_reachesIn h output
    apply Nat.cast_le.mpr
    unfold r afterHalt
    omega

end SantaClaus
