import OAI.Optimization.LinearProgramming.RAM.FrameFirstHeader
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess
import EF1FPO.StronglyPolynomial.ParametricBracket

/-! Native public ordinal budget and stored-root width. -/
set_option autoImplicit false
open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape RAM.Call
open EF1FPO.V5RamSize

namespace EF1FPO.V5ParametricBudgetRAM

abbrev Mem := Memory ℚ

structure Ports (N : ℕ) where
  n : Fin N
  m : Fin N
  ordinal : Fin N

structure Separate {N : ℕ} (R : Ports N) : Prop where
  dims : R.n ≠ R.m
  nn : R.n ≠ R.ordinal
  mn : R.m ≠ R.ordinal

def D0 (C e n m : ℕ) : ℕ := RAM.polyBound C e (n+m)
def dims {N : ℕ} (R : Ports N) : AddressTerm N := .reg R.n + .reg R.m + 1
def ordinalTerm {N : ℕ} (R : Ports N) (C e : ℕ) : AddressTerm N := .val C * addressPower (dims R) e

def plan {N : ℕ} (R : Ports N) (C e : ℕ) : HeaderPlan N :=
  [(R.ordinal,ordinalTerm R C e)]
def block {N : ℕ} (R : Ports N) (C e : ℕ) : Block := HeaderPlan.code N (plan R C e)
def fragment {N : ℕ} (R : Ports N) (C e : ℕ) : Fragment := .ofBlock (block R C e)
def scratchEnd {N : ℕ} (R : Ports N) (C e : ℕ) : ℕ := indexLimitBlock (block R C e)

noncomputable def setupPoly {N : ℕ} (R : Ports N) (C e : ℕ) : Polynomial ℕ := HeaderPlan.budget (plan R C e)
noncomputable def ordinalPoly (C e : ℕ) : Polynomial ℕ := Polynomial.C C * (Polynomial.X+1)^e
noncomputable def replayPoly (C e admin : ℕ) : Polynomial ℕ := Polynomial.C (2+3*admin) * (ordinalPoly C e)^2
noncomputable def totalPoly {N : ℕ} (R : Ports N) (C e admin : ℕ) : Polynomial ℕ :=
  setupPoly R C e + replayPoly C e admin

def probeWidth (H : ℕ) : ℕ := 4*H+7

structure Ready {N : ℕ} (R : Ports N) (C e n m : ℕ) (s t : Mem) : Prop where
  rows : t.index R.n = n
  goods : t.index R.m = m
  ordinal : t.index R.ordinal = D0 C e n m
  data : t.data = s.data
  lowFrame : ∀ j : Fin N, j ≠ R.ordinal → t.index j = s.index j
  highFrame : ∀ j, scratchEnd R C e ≤ j → t.index j = s.index j

theorem ordinal_value {N : ℕ} (R : Ports N) (C e : ℕ) (env : Fin N → ℕ) :
    (ordinalTerm R C e).value env = D0 C e (env R.n) (env R.m) := by
  change C * (addressPower (dims R) e).value env = _
  rw [addressPower_value]
  rfl

theorem plan_cost_congr {N : ℕ} (R : Ports N) (C e : ℕ) (x y : Fin N → ℕ)
    (hn : x R.n = y R.n) (hm : x R.m = y R.m) : (plan R C e).cost x = (plan R C e).cost y := by
  have hd : (dims R).value x = (dims R).value y := by
    change x R.n + x R.m + 1 = y R.n + y R.m + 1
    rw [hn, hm]
  have hc : (dims R).cost x = (dims R).cost y := by
    change 1 + (1 + (2 + 4 * x R.m)) + (1 + (2 + 4 * 1)) =
      1 + (1 + (2 + 4 * y R.m)) + (1 + (2 + 4 * 1))
    rw [hm]
  have hv (k : ℕ) : (addressPower (dims R) k).value x = (addressPower (dims R) k).value y := by
    rw [addressPower_value, addressPower_value, hd]
  have hpow (k : ℕ) : (addressPower (dims R) k).cost x = (addressPower (dims R) k).cost y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [addressPower, AddressTerm.cost, AddressTerm.value, AddressOp.cost]
      rw [ih, hc, hv, hd]
  change (ordinalTerm R C e).cost x + 1 + 0 = (ordinalTerm R C e).cost y + 1 + 0
  simp only [ordinalTerm, AddressTerm.cost, AddressTerm.value, AddressOp.cost]
  rw [hpow, hv]

theorem block_correct {N : ℕ} (R : Ports N) (C e n m : ℕ) (h : Separate R) (s : Mem) (P : ℚ → Prop)
    (safe : s.AllData P) (hn : s.index R.n = n) (hm : s.index R.m = m) :
    ∃ t k, Block.Eval (Memory.AllData P) (block R C e) s k t ∧ k ≤ (setupPoly R C e).eval (n+m) ∧
      Ready R C e n m s t := by
  let env (i : Fin N) := s.index i
  let projected (i : Fin N) := if i = R.n then n else if i = R.m then m else 0
  have epn : env R.n = projected R.n := by simpa [env, projected] using hn
  have epm : env R.m = projected R.m := by simpa [env, projected, h.dims.symm] using hm
  have eb (i : Fin N) : projected i ≤ n+m := by
    unfold projected
    split
    · omega
    · split <;> omega
  obtain ⟨t,k,run,hk,td,out⟩ := HeaderPlan.correct (P := P) (plan R C e) N (le_rfl) s env
    (fun _ => rfl) safe
  have ht : (plan R C e).cost env ≤ (setupPoly R C e).eval (n+m) := by
    rw [plan_cost_congr R C e env projected epn epm]
    exact HeaderPlan.cost_le _ _ _ eb
  have val : (ordinalTerm R C e).value env = D0 C e n m := by
    rw [ordinal_value R C e env]
    exact congrArg₂ (D0 C e) hn hm
  have low (i : Fin N) (hi : i ≠ R.ordinal) : t.index i = s.index i := by
    simpa only [plan, HeaderPlan.output, Function.update_of_ne hi, env] using out i
  have cap : t.index R.ordinal = D0 C e n m := by
    simpa only [plan, HeaderPlan.output, Function.update_self, val] using out R.ordinal
  have frame (i : ℕ) (hi : scratchEnd R C e ≤ i) : t.index i = s.index i :=
    run.index_frame (indexWritesBelow_of_direct _ _ (header_direct (plan R C e) N) le_rfl) hi
  exact ⟨t,k,run,hk.trans ht,⟨(low R.n h.nn).trans hn,(low R.m h.mn).trans hm,cap,td,low,frame⟩⟩

theorem fixedAccess {N : ℕ} (R : Ports N) (C e : ℕ) : (fragment R C e).FixedAccess := by
  unfold fragment
  infer_instance

theorem replay_fixedAccess {N : ℕ} (R : Ports N) (C e : ℕ) (body : Fragment) [body.FixedAccess] :
    ((fragment R C e).seq body).FixedAccess := by
  letI := fixedAccess R C e
  infer_instance

theorem run_setup {N : ℕ} (R : Ports N) (C e n m : ℕ) (h : Separate R) (s : Mem) (P : ℚ → Prop)
    (safe : s.AllData P) (hn : s.index R.n = n) (hm : s.index R.m = m) :
    ∃ t, (fragment R C e).Run P s ((setupPoly R C e).eval (n+m)) t ∧ Ready R C e n m s t := by
  obtain ⟨t,_,he,hc,hr⟩ := block_correct R C e n m h s P safe hn hm
  exact ⟨t,(Fragment.Run.ofBlock he).mono hc,hr⟩

theorem square_poly (C e n m : ℕ) : (D0 C e n m)^2 = RAM.polyBound (C^2) (2*e) (n+m) := by
  unfold D0 RAM.polyBound
  rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]

theorem replay_eval (C e n m admin : ℕ) : (replayPoly C e admin).eval (n+m) = (2+3*admin)*(D0 C e n m)^2 := by
  simp [replayPoly, ordinalPoly, D0, RAM.polyBound]

theorem rerun_bound (C e n m admin : ℕ) (hC : 0<C) (out : V5ParametricBracket.Outcome)
    (calls : out.calls.length ≤ 2*D0 C e n m) :
    out.cost (D0 C e n m) admin ≤ (replayPoly C e admin).eval (n+m) := by
  rw [replay_eval]
  apply V5ParametricBracket.quadraticCost _ _ _ _ calls
  exact Nat.mul_pos hC (Nat.pow_pos (Nat.succ_pos _))

theorem setup_then_replay {N : ℕ} (R : Ports N) (C e n m admin : ℕ) (h : Separate R)
    (s : Mem) (P : ℚ → Prop) (safe : s.AllData P) (hn : s.index R.n = n) (hm : s.index R.m = m)
    (body : Fragment) [body.FixedAccess]
    (replay : ∀ t, Ready R C e n m s t → t.AllData P →
      ∃ u, body.Run P t ((2+3*admin)*(D0 C e n m)^2) u) :
    ∃ u, ((fragment R C e).seq body).Run P s ((totalPoly R C e admin).eval (n+m)) u := by
  obtain ⟨t,setup,ready⟩ := run_setup R C e n m h s P safe hn hm
  obtain ⟨u,run⟩ := replay t ready setup.safe_end
  refine ⟨u,?_⟩
  simpa only [totalPoly, Polynomial.eval_add, replay_eval] using setup.seq run

theorem midpoint_scratch {H : ℕ} (b : V5ParametricBracket.Bracket) (stored : b.Sized H) :
    ratBits b.probe ≤ probeWidth H ∧ ratBits (b.lo+1) ≤ probeWidth H ∧
      ∀ hi ∈ b.hi, ratBits (b.lo+hi) ≤ probeWidth H ∧ ratBits ((b.lo+hi)/2) ≤ probeWidth H := by
  have one : Height 0 (1 : ℚ) := by unfold Height; decide
  have two : Height 1 (2 : ℚ) := by unfold Height; decide
  have fit {q : ℚ} {k : ℕ} (h : Height k q) (hk : k ≤ 2*H+2) : ratBits q ≤ probeWidth H := by
    have bits := (h.mono hk).ratBits
    unfold probeWidth
    omega
  have finite (r : ℚ) (hr : r ∈ b.hi) :
      ratBits (b.lo+r) ≤ probeWidth H ∧ ratBits ((b.lo+r)/2) ≤ probeWidth H := by
    have hsum := stored.1.add (stored.2 r hr)
    exact ⟨fit hsum (by omega),fit (hsum.div two) (by omega)⟩
  have unbounded : ratBits (b.lo+1) ≤ probeWidth H := fit (stored.1.add one) (by omega)
  refine ⟨?_,unbounded,finite⟩
  cases hu : b.hi with
  | none => simpa only [V5ParametricBracket.Bracket.probe,hu] using unbounded
  | some r => simpa only [V5ParametricBracket.Bracket.probe,hu] using (finite r (by simp [hu])).2

theorem midpoint_from_bits {B : ℕ} (b : V5ParametricBracket.Bracket) (lo : ratBits b.lo ≤ B)
    (hi : ∀ q ∈ b.hi, ratBits q ≤ B) : ratBits b.probe ≤ probeWidth B := by
  exact (midpoint_scratch b ⟨height_of_ratBits lo,fun q hq => height_of_ratBits (hi q hq)⟩).1

end EF1FPO.V5ParametricBudgetRAM
