import EF1FPO.FixedAgents.Allocate
import EF1FPO.FixedAgents.Solver
import EF1FPO.StronglyPolynomial.ProducerScale
import EF1FPO.StronglyPolynomial.Grid
import EF1FPO.StronglyPolynomial.Round

/-! Theorem 4. The same uniform scalar program prepares the input, computes
greatest weights, and returns a complete allocation. -/

set_option autoImplicit false

namespace EF1FPO

open ArithmeticPrograms

namespace FixedAgents

def fixedAgentsAlg {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (hn : 0 < n) (a b : Fin n → Fin m → R) : M (Fin m → Fin n) := do
  let packet ← prepareAlg ops a b
  let w ← solveSingletonAlg ops hn packet.values
  let owners ← roundAlg ops hn packet.values w
  return restoreOwners hn packet owners

def fixedAgentsCode {n : ℕ} (hn : 0 < n) (m : ℕ) : Script (Fin m → Fin n) :=
  fixedAgentsAlg Script.operations hn
    (fun i g => .input (2 * (i.val * m + g.val)))
    (fun i g => .input (2 * (i.val * m + g.val) + 1))

def inputMemory {n m : ℕ} (a b : Fin n → Fin m → ℕ) : Script.Memory :=
  let xs := (List.ofFn fun i : Fin n =>
    (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten.toArray
  ⟨fun j => xs[j]?.getD 0, #[]⟩

theorem inputMemory_pair {n m : ℕ} (a b : Fin n → Fin m → ℕ) (i : Fin n) (g : Fin m) :
    (inputMemory a b).HasValue (.input (2 * (i.val * m + g.val))) (a i g : ℚ) ∧
      (inputMemory a b).HasValue (.input (2 * (i.val * m + g.val) + 1)) (b i g : ℚ) := by
  constructor
  · refine ⟨?_, fun j hj => nomatch hj⟩
    simp only [Script.Memory.get, inputMemory, List.getElem?_toArray]
    change ((V5RamBridge.input a b)[2 * (i.val * m + g.val)]?).getD 0 = _
    simpa using congrArg (fun x : Option ℚ => x.getD 0)
      (V5ProducerScale.input_pair a b i g (0 : Fin 2))
  · refine ⟨?_, fun j hj => nomatch hj⟩
    simp only [Script.Memory.get, inputMemory, List.getElem?_toArray]
    change ((V5RamBridge.input a b)[2 * (i.val * m + g.val) + 1]?).getD 0 = _
    simpa using congrArg (fun x : Option ℚ => x.getD 0)
      (V5ProducerScale.input_pair a b i g (1 : Fin 2))

private theorem logAllowance_mono {m r : ℕ} (h : m ≤ r) : logAllowance m ≤ logAllowance r := by
  unfold logAllowance
  apply Nat.add_le_add_left
  apply (Nat.le_log2 (by omega : r + 1 ≠ 0)).mpr
  exact (Nat.log2_self_le (by omega : m + 1 ≠ 0)).trans (by omega)

theorem logAllowance_shift_le (n m : ℕ) :
    logAllowance (m + n) ≤ (n + 1) * logAllowance m := by
  have hn : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have hm := (Nat.log2_lt (by omega : m + 1 ≠ 0)).mp (Nat.lt_succ_self (Nat.log2 (m + 1)))
  have hbound : m + n + 1 < 2 ^ (n + (Nat.log2 (m + 1) + 1)) := by
    calc
      m + n + 1 ≤ (n + 1) * (m + 1) := by nlinarith
      _ ≤ 2 ^ n * (m + 1) := Nat.mul_le_mul_right (m + 1) hn
      _ < 2 ^ n * 2 ^ (Nat.log2 (m + 1) + 1) :=
        Nat.mul_lt_mul_of_pos_left hm (Nat.pow_pos (by decide))
      _ = _ := (pow_add 2 _ _).symm
  have hl := (Nat.log2_lt (by omega : m + n + 1 ≠ 0)).mpr hbound
  unfold logAllowance
  nlinarith

private theorem combined_cost (n m k Cp Cs Cr p s r : ℕ) (hk : k ≤ m + n)
    (hp : p ≤ Cp * (m + 1))
    (hs : s ≤ Cs * (k + 1) * logAllowance k ^ (n - 1))
    (hr : r ≤ Cr * (k + 1)) :
    p + s + r ≤
      (Cp + Cs * (n + 1) * (n + 1) ^ (n - 1) + Cr * (n + 1)) *
        (m + 1) * logAllowance m ^ (n - 1) := by
  have hk' : k + 1 ≤ (n + 1) * (m + 1) := by nlinarith
  have hl : logAllowance k ≤ (n + 1) * logAllowance m :=
    (logAllowance_mono hk).trans (logAllowance_shift_le n m)
  have he : 1 ≤ logAllowance m ^ (n - 1) := Nat.pow_pos (logAllowance_pos m)
  have hp' : p ≤ Cp * (m + 1) * logAllowance m ^ (n - 1) :=
    hp.trans (by simpa using Nat.mul_le_mul_left (Cp * (m + 1)) he)
  have hs' : s ≤ (Cs * (n + 1) * (n + 1) ^ (n - 1)) *
      (m + 1) * logAllowance m ^ (n - 1) := by
    calc
      s ≤ Cs * (k + 1) * logAllowance k ^ (n - 1) := hs
      _ ≤ Cs * ((n + 1) * (m + 1)) * ((n + 1) * logAllowance m) ^ (n - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Cs hk') (Nat.pow_le_pow_left hl _)
      _ = _ := by rw [mul_pow]; ac_rfl
  have hr' : r ≤ Cr * (n + 1) * (m + 1) * logAllowance m ^ (n - 1) := by
    have h := hr.trans (Nat.mul_le_mul_left Cr hk')
    rw [← Nat.mul_assoc] at h
    exact h.trans (by simpa using Nat.mul_le_mul_left (Cr * (n + 1) * (m + 1)) he)
  calc
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hp' hs') hr'
    _ = _ := by ring

private theorem prepared_private {I : Instance} {mode : Bool} (P : EF1FPO.Preparation I mode)
    (hP : P.IsPreparation) :
    ∀ i, ∃ g, P.prepared.v i g = 1 / 4 ∧ ∀ j, j ≠ i → P.prepared.v j g = 0 := by
  change ∀ i : I.Agent, ∃ g : P.prepared.Good, P.v i g = 1 / 4 ∧
    ∀ j : I.Agent, j ≠ i → P.v j g = 0
  intro i
  refine ⟨P.auxiliaryColumn i, ?_, fun j hj => ?_⟩
  · simpa using hP.2.2.2 i i
  · simpa [hj] using hP.2.2.2 j i

private theorem prepared_solver_inputs {I : Instance} {mode : Bool}
    (P : EF1FPO.Preparation I mode) (hP : P.IsPreparation) :
    HasPrivateGoods P.prepared ∧ PositiveColumns P.prepared := by
  refine ⟨fun i => ?_, P.prepared_positive_goods hP⟩
  obtain ⟨g, hg, hother⟩ := prepared_private P hP i
  exact ⟨g, by rw [hg]; norm_num, hother⟩

private theorem ready_at_singletons {I : Instance} {mode : Bool} (P : EF1FPO.Preparation I mode)
    (hP : P.IsPreparation) (q : P.prepared.Agent → ℚ)
    (hq : (BlockData.singletonBlocks P.prepared.n).IsGreatestScale P.prepared
      (fun i => (q i : ℝ))) :
    let w : P.prepared.Weights := fun i => (q i : ℝ)
    P.prepared.Positive w ∧ P.prepared.IsForest w ∧ P.prepared.Covers w ∧
      P.prepared.ForcedFeasible w := by
  let w : P.prepared.Weights := fun i => (q i : ℝ)
  have hpos : P.prepared.Positive w :=
    BlockData.greatestScale_positive (BlockData.singletonBlocks_valid _) hq
  have hw : (BlockData.singletonBlocks P.prepared.n).weights w = w := by
    ext i
    simp [BlockData.singletonBlocks, BlockData.weights]
  have hf := hq.1.2
  change P.prepared.ForcedFeasible ((BlockData.singletonBlocks P.prepared.n).weights w) at hf
  rw [hw] at hf
  have hcap := V5Grid.cap_of_private P.prepared (prepared_private P hP) hpos hf
  exact V5Round.ready P hP q (BlockData.singletonBlocks_greatest_weights _ hq hpos hcap)

private theorem fair_recovery {n m : ℕ} (hn : 0 < n) (a b : V5Preparation.Table n m)
    (hb : ∀ i g, 0 < b i g) (P : EF1FPO.Preparation (V5Preparation.integral hn a b) true)
    (hP : P.IsPreparation) (A : P.prepared.Allocation)
    (B : (V5Preparation.input hn a b).Allocation) (hB : P.IsRecoveredAllocation A B)
    (w : P.prepared.Weights) (hw : P.prepared.Positive w)
    (hs : P.prepared.IsSupported w A) (ha : P.prepared.IsEF1 A) :
    (V5Preparation.input hn a b).IsEF1 B ∧ (V5Preparation.input hn a b).IsFPO B := by
  obtain ⟨B', _, hB', hEF1, hFPO, _, _⟩ := V5Preparation.recover P hb hP A ha w hw hs
  have he : B = B' := by
    funext g
    by_cases hg : ∃ j, P.keptGood j = g
    · obtain ⟨j, rfl⟩ := hg
      exact (hB.1 j).trans (hB'.1 j).symm
    · have hz (i : Fin n) : (V5Preparation.integral hn a b).v i g = 0 :=
        le_antisymm (le_of_not_gt (fun hi => hg ((hP.2.1 g).mpr ⟨i, hi⟩)))
          ((V5Preparation.integral hn a b).nonneg i g)
      exact (hB.2 g hz).trans (hB'.2 g hz).symm
  exact he.symm ▸ ⟨hEF1, hFPO⟩

private theorem counted_fixedAgents_certified (n : ℕ) (hn : 0 < n) : ∃ C : ℕ,
    ∀ (m : ℕ) (a b : Fin n → Fin m → ℕ) (hb : ∀ i g, 0 < b i g),
      let run := fixedAgentsAlg Arithmetic.counted hn (fun i g => (a i g : ℚ))
        (fun i g => (b i g : ℚ))
      let I := V5Preparation.input hn a b
      run.cost ≤ C * (m + 1) * logAllowance m ^ (n - 1) ∧
        I.IsEF1 run.value ∧ I.IsFPO run.value := by
  obtain ⟨Cp, hPrepare⟩ := prepare_certified n
  obtain ⟨Cs, hSolve⟩ := solveSingleton_cost n
  obtain ⟨Cr, hRound⟩ := round_certified n
  refine ⟨Cp + Cs * (n + 1) * (n + 1) ^ (n - 1) + Cr * (n + 1), ?_⟩
  intro m a b hb
  let aq : Fin n → Fin m → ℚ := fun i g => (a i g : ℚ)
  let bq : Fin n → Fin m → ℚ := fun i g => (b i g : ℚ)
  let prep := prepareAlg Arithmetic.counted aq bq
  obtain ⟨prepCost, keptLe, hnonneg, hprep⟩ := hPrepare m hn a b hb
  let P := prep.value.asPreparation hn a b hnonneg
  let I := V5Preparation.input hn a b
  let k := prep.value.kept.length + n
  let solved := solveSingletonAlg Arithmetic.counted hn prep.value.values
  let rounded := roundAlg Arithmetic.counted hn prep.value.values solved.value
  let output := restoreOwners hn prep.value rounded.value
  simp only [fixedAgentsAlg, Counted.cost_bind, Counted.value_bind, Counted.cost_pure,
    Counted.value_pure, Nat.add_zero]
  change prep.cost + (solved.cost + rounded.cost) ≤ _ ∧ I.IsEF1 output ∧ I.IsFPO output
  have hk : k ≤ m + n := Nat.add_le_add_right keptLe n
  have ⟨hPrivate, hColumns⟩ := prepared_solver_inputs P hprep
  have hgreatest := solveSingleton_correct P.prepared hPrivate hColumns
  obtain ⟨hpos, hforest, hcover, hforced⟩ := ready_at_singletons P hprep solved.value hgreatest
  obtain ⟨roundCost, hsupported, hfair⟩ :=
    hRound P.prepared rfl solved.value hpos hforest hcover hforced
  have hcost := combined_cost n m k Cp Cs Cr prep.cost solved.cost rounded.cost hk
    prepCost (hSolve k hn prep.value.values) roundCost
  have hout : P.IsRecoveredAllocation rounded.value output :=
    restore_certified hn a b prep.value hnonneg hprep rounded.value
  exact ⟨by simpa only [Nat.add_assoc] using hcost, fair_recovery hn a b hb P hprep rounded.value output hout
    (fun i => (solved.value i : ℝ)) hpos hsupported hfair⟩

private theorem fixedAgentsAlg_refines {n m : ℕ} (hn : 0 < n) (s : Script.Memory)
    (ar br : Fin n → Fin m → Register) (aq bq : Fin n → Fin m → ℚ)
    (ha : ∀ i g, s.HasValue (ar i g) (aq i g)) (hb : ∀ i g, s.HasValue (br i g) (bq i g)) :
    Script.Refines (fun _ ownersR ownersQ => ownersR = ownersQ) s
      (fixedAgentsAlg Script.operations hn ar br) (fixedAgentsAlg Arithmetic.counted hn aq bq) := by
  unfold fixedAgentsAlg
  refine (prepare_refines s ar br aq bq ha hb).bind ?_
  intro t p q _ hpq
  rcases p with ⟨kept, vr⟩
  rcases q with ⟨kept', vq⟩
  obtain ⟨heq, hvalues⟩ := hpq
  change kept = kept' at heq
  subst kept'
  have hmat (i : Fin n) (g : Fin (kept.length + n)) : t.HasValue (vr i g) (vq i g) := by
    simpa using hvalues i g
  refine (solveSingleton_refines hn t vr vq hmat).bind ?_
  intro u wr wq hu hw
  refine (round_refines hn u vr vq wr wq (fun i g => (hmat i g).of_extends hu) hw).bind ?_
  intro last ownersR ownersQ _ hOwners
  exact Script.Refines.pure (by subst ownersQ; rfl)

theorem fixedAgentsCode_certified (n : ℕ) (hn : 0 < n) : ∃ C : ℕ,
    ∀ (m : ℕ) (a b : Fin n → Fin m → ℕ) (hb : ∀ i g, 0 < b i g),
      let run := (fixedAgentsCode hn m).eval (inputMemory a b)
      let I := V5Preparation.input hn a b
      run.cost ≤ C * (m + 1) * logAllowance m ^ (n - 1) ∧
        I.IsEF1 run.value.1 ∧ I.IsFPO run.value.1 := by
  obtain ⟨C, hC⟩ := counted_fixedAgents_certified n hn
  refine ⟨C, ?_⟩
  intro m a b hb
  let aq : Fin n → Fin m → ℚ := fun i g => (a i g : ℚ)
  let bq : Fin n → Fin m → ℚ := fun i g => (b i g : ℚ)
  let ar : Fin n → Fin m → Register := fun i g => .input (2 * (i.val * m + g.val))
  let br : Fin n → Fin m → Register := fun i g => .input (2 * (i.val * m + g.val) + 1)
  let run := (fixedAgentsCode hn m).eval (inputMemory a b)
  let counted := fixedAgentsAlg Arithmetic.counted hn aq bq
  have heq : run.cost = counted.cost ∧ run.value.1 = counted.value :=
    fixedAgentsAlg_refines hn _ ar br aq bq
      (fun i g => (inputMemory_pair a b i g).1) (fun i g => (inputMemory_pair a b i g).2)
  let I := V5Preparation.input hn a b
  change run.cost ≤ _ ∧ I.IsEF1 run.value.1 ∧ I.IsFPO run.value.1
  rw [heq.1, heq.2]
  exact hC m a b hb

end FixedAgents

theorem ef1_fpo_fixed_agents (n : ℕ) (hn : 0 < n) :
    ∃ (C : ℕ) (program : (m : ℕ) → Script (Fin m → Fin n)),
      ∀ (m : ℕ) (a b : Fin n → Fin m → ℕ) (hb : ∀ i g, 0 < b i g),
        let run := (program m).eval (FixedAgents.inputMemory a b)
        let I := V5Preparation.input hn a b
        run.cost ≤ C * (m + 1) * FixedAgents.logAllowance m ^ (n - 1) ∧
          I.IsEF1 run.value.1 ∧ I.IsFPO run.value.1 := by
  obtain ⟨C, hC⟩ := FixedAgents.fixedAgentsCode_certified n hn
  exact ⟨C, FixedAgents.fixedAgentsCode hn, hC⟩

end EF1FPO
