import Algorithms.SC.UniformDraw
import Algorithms.SC.FiniteProgram

/-! A deterministic stack controller with adaptive uniform integer draws.

Entering a marked control state calls the sampler before the continuation.
The two designated registers store the threshold and the reversed answer.
The controller starts immediately, without an initial call. -/
namespace SantaClaus
noncomputable section

/-- A lower bound on the time remaining in the current trial, with a
restart increasing the bound again. -/
def drawRemaining (c : Config uniformDraw) : ℕ :=
  match c.state with
  | none => 0
  | some q =>
    match drawCode.symm q with
    | .inl _ => 2*(c.workStacks 0).length + (c.workStacks 2).length + 2
    | .inr _ => (c.workStacks 2).length + 1

theorem drawRemaining_step (c : Config uniformDraw) (b : Bool) :
    drawRemaining c ≤ drawRemaining (advance c b) + 1 := by
  rcases c with ⟨_|q,s,r⟩
  · simp [drawRemaining]
  change Fin (Fintype.card DrawState) at q
  obtain ⟨q,rfl⟩ := drawCode.surjective q
  have hc : (⟨some (drawCode q),s,r⟩ : Config uniformDraw) =
      drawConfig (some q) (s 0) (s 1) (s 2) r := by
    unfold drawConfig
    congr 1
    funext i
    change Fin 3 at i
    fin_cases i <;> rfl
  rw [hc]
  generalize s 0 = xs
  generalize s 1 = ys
  generalize s 2 = zs
  cases q with
  | inl o =>
    cases xs <;> simp [drawRemaining, advance, drawConfig, uniformDraw, drawStep, StackAction.apply]
    omega
  | inr a =>
    cases zs <;> cases a <;> simp [drawRemaining, advance, drawConfig, uniformDraw,
      drawStep, StackAction.apply]

-- uses: drawStart drawWidth
theorem drawRemaining_start {d : ℕ} (hd : 0 < d) :
    drawRemaining (execute uniformDraw (drawInput d) []) = drawClock d := by
  rw [drawStart]
  simp [drawRemaining, drawConfig, uniformDraw, drawWidth hd, drawClock]
  omega

abbrev ControlStack (K : Type) := K ⊕ Bool
abbrev DriverStack (K : Type) := ControlStack K ⊕ Bool
abbrev DriverState (Q : Type) := Q ⊕ (Q × Fin uniformDraw.states)

structure DrawController (Q K : Type) where
  program : FiniteProgram Q (ControlStack K)
  asks : Q → Bool

variable {Q K : Type} (P : DrawController Q K)

def DrawController.enter (q : Q) : DriverState Q :=
  if P.asks q then .inr (q, uniformDraw.start) else .inl q

def driverResume (q : Q) (s : Option (Fin uniformDraw.states)) : DriverState Q :=
  match s with
  | none => .inl q
  | some u => .inr (q, u)

def driverRegisters (x : K → Word) (input answer : Word) : ControlStack K → Word
  | .inl k => x k
  | .inr false => input
  | .inr true => answer

def driverStacks (s : ControlStack K → Word) (cand seen : Word) : DriverStack K → Word
  | .inl k => s k
  | .inr false => cand
  | .inr true => seen

def DrawController.fixedCoin (b : Bool) : FiniteProgram (DriverState Q) (DriverStack K) where
  start := .inl P.program.start
  input := .inl P.program.input
  step
    | .inl q, top =>
      let a := P.program.step q fun k => top (.inl k)
      (a.1.map P.enter, fun
        | .inl k => a.2.1 k
        | .inr _ => .keep, a.2.2)
    | .inr (q,u), top =>
      let a := uniformDraw.step u ![top (.inl (.inr false)), top (.inr false), top (.inr true)] b
      (some (driverResume q a.1), fun
        | .inl (.inl _) => .keep
        | .inl (.inr false) => a.2.1 0
        | .inl (.inr true) =>
          match a.2.2 with
          | none => .keep
          | some y => .push y
        | .inr false => a.2.1 1
        | .inr true => a.2.1 2, none)

variable [Fintype Q] [Fintype K]

def DrawController.machine : RandomMachine where
  states := (P.fixedCoin false).compile.states
  extra := (P.fixedCoin false).compile.extra
  start := (P.fixedCoin false).compile.start
  step q top b := (P.fixedCoin b).compile.step q top ()

def DrawController.liftConfig (b : Bool) (c : Config (P.fixedCoin b).compile) :
    Config P.machine := ⟨c.state, c.workStacks, c.revOut⟩

def DrawController.cfg (s : Option (DriverState Q)) (x : DriverStack K → Word) (r : Word) :
    Config P.machine :=
  P.liftConfig false ((P.fixedCoin false).config s x r)

def DrawController.ready (q : Option Q) (s : ControlStack K → Word) (r : Word) :
    Config P.machine :=
  P.cfg (q.map Sum.inl) (driverStacks s [] []) r

def DrawController.embedded (q : Q) (x : K → Word) (r : Word) (c : Config uniformDraw) :
    Config P.machine :=
  P.cfg (some (driverResume q c.state))
    (driverStacks (driverRegisters x (c.workStacks 0) c.revOut) (c.workStacks 1) (c.workStacks 2)) r

def DrawController.call (q : Q) (x : K → Word) (r : Word) (d : ℕ) : Config P.machine :=
  P.embedded q x r (execute uniformDraw (drawInput d) [])

def DrawController.returned (q : Q) (x : K → Word) (r : Word) (d j : ℕ) : Config P.machine :=
  P.ready (some q) (driverRegisters x (drawInput d) (natBits j).reverse) r

-- uses: FiniteProgram.stacks_input
theorem DrawController.start [DecidableEq K] (input : Word) :
    execute P.machine input [] =
      P.ready (some P.program.start) (fun k => if k = P.program.input then input else []) [] := by
  unfold execute DrawController.ready DrawController.cfg DrawController.liftConfig
  simp only [List.foldl_nil, FiniteProgram.config]
  congr 1
  funext i
  let e := (P.fixedCoin false).stacks
  obtain ⟨j, rfl⟩ := e.surjective i
  have he : (e j).val = 0 ↔ j = (P.fixedCoin false).input := by
    change (e j).val = (0 : Fin (Fintype.card (DriverStack K)-1+1)).val ↔ _
    rw [← Fin.ext_iff,
      ← FiniteProgram.stacks_input (P.fixedCoin false)]
    exact e.injective.eq_iff
  change (if (e j).val = 0 then input else []) =
    driverStacks (fun k => if k = P.program.input then input else []) [] [] (e.symm (e j))
  simp only [he,e.symm_apply_apply]
  rcases j with j|(_|_) <;> simp [DrawController.fixedCoin, driverStacks]

-- uses: FiniteProgram.advance_config
theorem DrawController.advance_cfg (q : DriverState Q) (s : DriverStack K → Word) (r : Word)
    (b : Bool) :
    advance (P.cfg (some q) s r) b =
      let a := (P.fixedCoin b).transition q s r
      P.cfg a.1 a.2.1 a.2.2 := by
  exact congrArg (P.liftConfig b) ((P.fixedCoin b).advance_config q s r)

-- uses: DrawController.advance_cfg
theorem DrawController.control_step (q : Q) (s : ControlStack K → Word) (r : Word) (b : Bool) :
    advance (P.ready (some q) s r) b =
      let a := P.program.transition q s r
      P.cfg (a.1.map P.enter) (driverStacks a.2.1 [] []) a.2.2 := by
  change advance (P.cfg (some (.inl q)) (driverStacks s [] []) r) b = _
  rw [P.advance_cfg]
  simp only [FiniteProgram.transition, DrawController.fixedCoin, driverStacks]
  congr 1
  funext k
  rcases k with k|(_|_) <;> rfl

-- uses: DrawController.control_step
theorem DrawController.continue_step {q : Q} {s : ControlStack K → Word} {r : Word}
    {q' : Option Q} {s' : ControlStack K → Word} {r' : Word}
    (h : P.program.transition q s r = (q',s',r'))
    (hc : ∀ a, q' = some a → P.asks a = false) (b : Bool) :
    advance (P.ready (some q) s r) b = P.ready q' s' r' := by
  rw [P.control_step, h]
  cases q' with
  | none => rfl
  | some a => simp [DrawController.enter, hc a rfl, DrawController.ready]

-- uses: DrawController.control_step drawStart
theorem DrawController.call_step {q : Q} {s : ControlStack K → Word} {r : Word}
    {q' : Q} {x : K → Word} {d : ℕ} {r' : Word}
    (h : P.program.transition q s r = (some q',driverRegisters x (drawInput d) [],r'))
    (hc : P.asks q' = true) (b : Bool) :
    advance (P.ready (some q) s r) b = P.call q' x r' d := by
  rw [P.control_step, h, DrawController.call, drawStart]
  simp [DrawController.enter, hc, DrawController.embedded, drawConfig, uniformDraw, driverResume]

-- uses: DrawController.advance_cfg
theorem DrawController.embedded_step (q : Q) (x : K → Word) (r : Word)
    (c : Config uniformDraw) (hc : c.state ≠ none) (b : Bool) :
    advance (P.embedded q x r c) b = P.embedded q x r (advance c b) := by
  rcases c with ⟨_|u,w,y⟩
  · contradiction
  have he : (![(w 0).head?, (w 1).head?, (w 2).head?] : Fin (uniformDraw.extra+1) → Option Bool) =
      (fun i => (w i).head?) := by
    funext i
    change Fin 3 at i
    fin_cases i <;> rfl
  unfold DrawController.embedded
  rw [P.advance_cfg]
  have stepEq := congrArg (fun top => uniformDraw.step u top b) he
  simp only [FiniteProgram.transition, DrawController.fixedCoin, driverStacks,
    driverRegisters, driverResume, advance, Option.toList_none, List.nil_append]
  rw [stepEq]
  congr 1
  funext k
  rcases k with (k|(_|_))|(_|_) <;> try rfl
  generalize (uniformDraw.step u (fun i => (w i).head?) b).2.2 = z
  cases z <;> rfl

-- uses: DrawController.embedded_step drawRemaining_step
theorem DrawController.embedded_run (q : Q) (x : K → Word) (r : Word)
    (c : Config uniformDraw) (bs : Word) (h : bs.length ≤ drawRemaining c) :
    bs.foldl advance (P.embedded q x r c) = P.embedded q x r (bs.foldl advance c) := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at h
    have hn : c.state ≠ none := by
      intro he
      simp [drawRemaining, he] at h
    rw [List.foldl_cons, P.embedded_step _ _ _ _ hn, List.foldl_cons]
    exact ih _ (by have := drawRemaining_step c b; omega)

-- uses: DrawController.embedded_run drawTrial drawRemaining_start execute_append
theorem DrawController.trial (q : Q) (x : K → Word) (r : Word) {d : ℕ} (hd : 0 < d)
    (b : Fin (Nat.clog 2 d) → Bool) (pad : Word) (hp : pad.length = Nat.clog 2 d + 2) :
    (List.ofFn b ++ pad).foldl advance (P.call q x r d) =
      if d ≤ drawValue b then P.call q x r d else P.returned q x r d (drawValue b) := by
  have hl : (List.ofFn b ++ pad).length ≤ drawRemaining (execute uniformDraw (drawInput d) []) := by
    rw [drawRemaining_start hd, List.length_append, List.length_ofFn, hp, drawClock]
  rw [DrawController.call, P.embedded_run _ _ _ _ _ hl, ← execute_append, List.nil_append,
    drawTrial hd b pad hp]
  split <;> rfl

end
end SantaClaus
