import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchNumeric
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.BranchWords

/-! Read back the exact affine branch and residual LP from its physical word. -/

set_option autoImplicit false
set_option maxHeartbeats 15000000

namespace FairDivision.FE.MixedManna.DivisibleMembership.BranchWords

open Complexity FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP SquareWords SquareUpdateWords
open Lax109476.RationalEncoding

private theorem allocationAddress {N : ℕ} (i g : Fin N) :
    let k := (stateCode N (.inl (i,g))).val
    k = N * i.val + g.val ∧ k < N * N ∧
      kind N k = 0 ∧ actor N k = i.val ∧ item N k = g.val := by
  let j : Fin (N * N) := finProdFinEquiv (i,g)
  have hval : (stateCode N (.inl (i,g))).val = j.val := by simp [stateCode, j]
  have hd : j.divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,g))
  have hm : j.modNat = g := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,g))
  have hdiv : j.val / N = i.val := congrArg Fin.val hd
  have hmod : j.val % N = g.val := congrArg Fin.val hm
  simp only [hval, kind, actor, item, j.isLt, ite_true, hdiv, hmod, and_true, true_and]
  simpa [j, Nat.mul_comm, Nat.add_comm] using finProdFinEquiv_apply_val (i,g)

private theorem rowAddress {N : ℕ} (i : Fin N) :
    let k := (stateCode N (.inr (.inl i))).val
    k = rowIndex N i.val ∧ kind N k = 1 ∧ actor N k = i.val := by
  have hval : (stateCode N (.inr (.inl i))).val = rowIndex N i.val := by
    simp [stateCode, finSumFinEquiv, rowIndex, Nat.add_comm]
  have h₀ : ¬ rowIndex N i.val < N * N := by unfold rowIndex; omega
  have h₁ : rowIndex N i.val < N * N + N := by unfold rowIndex; omega
  dsimp only
  rw [hval]
  simp only [kind, actor, h₀, h₁, ite_false, ite_true, true_and]
  simp [rowIndex]

private theorem columnAddress {N : ℕ} (g : Fin N) :
    let k := (stateCode N (.inr (.inr (.inl g)))).val
    k = colIndex N g.val ∧ kind N k = 2 ∧ actor N k = g.val := by
  have hval : (stateCode N (.inr (.inr (.inl g)))).val = colIndex N g.val := by
    simp [stateCode, finSumFinEquiv, colIndex, Nat.add_assoc, Nat.add_comm] <;> omega
  have h₀ : ¬ colIndex N g.val < N * N := by unfold colIndex; omega
  have h₁ : ¬ colIndex N g.val < N * N + N := by unfold colIndex; omega
  have h₂ : colIndex N g.val < N * N + N + N := by unfold colIndex; omega
  dsimp only
  rw [hval]
  simp only [kind, actor, h₀, h₁, h₂, ite_false, ite_true, true_and]
  simp [colIndex]

private theorem weightAddress {N : ℕ} (i : Fin N) :
    let k := (stateCode N (.inr (.inr (.inr i)))).val
    k = weightIndex N i.val ∧ kind N k = 3 ∧ actor N k = i.val := by
  have hval : (stateCode N (.inr (.inr (.inr i)))).val = weightIndex N i.val := by
    simp [stateCode, finSumFinEquiv, weightIndex, Nat.add_assoc, Nat.add_comm] <;> omega
  have h₀ : ¬ weightIndex N i.val < N * N := by unfold weightIndex; omega
  have h₁ : ¬ weightIndex N i.val < N * N + N := by unfold weightIndex; omega
  have h₂ : ¬ weightIndex N i.val < N * N + N + N := by unfold weightIndex; omega
  dsimp only
  rw [hval]
  simp only [kind, actor, h₀, h₁, h₂, ite_false, true_and]
  simp [weightIndex]

private theorem clip_fields {N : ℕ} (a : PacketData N) (j : StateCoordinate N) :
    let k := (stateCode N j).val
    low a.word k = rat (BranchInstance.low a.δ j) ∧
    high a.word k = rat (BranchInstance.high a.P j) ∧
    aConstant a.word k = rat (BranchInstance.raw a.v a.P j).constant ∧
    clipRaw a.word k = rat ((BranchInstance.raw a.v a.P j).eval (BranchInstance.pack a)) ∧
    clipSide a.word k = BranchInstance.chosen a j := by
  dsimp only
  have hz : size a.word = N := by simp only [PacketData.word, size_packet]
  have hP : priceLimitWord a.word = rat a.P := by simp only [PacketData.word, limit_packet]
  have hδ : floorWord a.word = rat a.δ := by simp only [PacketData.word, floor_packet]
  have fields : low a.word (stateCode N j).val = rat (BranchInstance.low a.δ j) ∧
      high a.word (stateCode N j).val = rat (BranchInstance.high a.P j) ∧
      aConstant a.word (stateCode N j).val = rat (BranchInstance.raw a.v a.P j).constant ∧
      clipRaw a.word (stateCode N j).val = rat ((BranchInstance.raw a.v a.P j).eval
        (BranchInstance.pack a)) := by
    rw [BranchNumeric.raw_at_sample]
    rcases j with ⟨i,g⟩ | (i | (g | i))
    · obtain ⟨_, _, hk, ha, hg⟩ := allocationAddress i g
      simp only [low, high, aConstant, clipRaw, hz, hk, ha, hg, BranchInstance.low,
        BranchInstance.high, BranchInstance.raw, BranchNumeric.rawStateQ, hP, hδ,
        ite_true, ite_false, reduceCtorEq, BranchInstance.minus, BranchInstance.plus,
        BranchInstance.alloc, BranchInstance.weight, BranchInstance.row, BranchInstance.col,
        BranchInstance.projection, BranchInstance.scale, RationalAffine.shift, RationalAffine.neg,
        mul_zero, neg_zero, add_zero, zero_add, run_rat, Op.eval, allocationRaw_exact, and_self]
    · obtain ⟨_, hk, ha⟩ := rowAddress i
      simp [low, high, aConstant, clipRaw, hz, hk, ha, BranchInstance.low, BranchInstance.high,
        BranchInstance.raw, BranchNumeric.rawStateQ, hP, hδ, BranchInstance.plus, BranchInstance.row,
        BranchInstance.alloc, BranchInstance.sumForms, BranchInstance.projection, RationalAffine.shift,
        run_rat, Op.eval, priceRaw_exact]
    · obtain ⟨_, hk, ha⟩ := columnAddress g
      simp [low, high, aConstant, clipRaw, hz, hk, ha, BranchInstance.low, BranchInstance.high,
        BranchInstance.raw, BranchNumeric.rawStateQ, hP, hδ, BranchInstance.plus, BranchInstance.col,
        BranchInstance.alloc, BranchInstance.sumForms, BranchInstance.projection, RationalAffine.shift,
        run_rat, Op.eval, priceRaw_exact]
    · obtain ⟨_, hk, ha⟩ := weightAddress i
      simp [low, high, aConstant, clipRaw, hz, hk, ha, BranchInstance.low, BranchInstance.high,
        BranchInstance.raw, BranchNumeric.rawStateQ, BranchNumeric.rawEnvQ, hP, hδ,
        BranchInstance.minus, BranchInstance.plus, BranchInstance.weight, BranchInstance.arc,
        BranchInstance.sumForms, BranchInstance.projection, RationalAffine.neg, weightRaw_exact]
  refine ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2, ?_⟩
  classical
  simp only [clipSide, BranchInstance.chosen, chooseClipBranch, fields.1, fields.2.1, fields.2.2.2,
    RationalWordOrderFP.le_exact, not_le]

private noncomputable def bit (test : Prop) : ℚ := by
  classical
  exact if test then 1 else 0

private theorem indicator_eq (test : Prop) : indicator test = rat (bit test) := by
  classical
  by_cases h : test <;> simp [indicator, bit, h]

private theorem stateProjection {N : ℕ} (j : StateCoordinate N) (c : Fin (vars N)) :
    (BranchInstance.projection (BranchInstance.forState j)).coefficient c =
      bit (c.val = (stateCode N j).val) := by
  simp [BranchInstance.projection, BranchInstance.forState, bit, Fin.ext_iff]

private theorem arcProjection {N : ℕ} (i j : Fin N) (c : Fin (vars N)) :
    (BranchInstance.arc i j).coefficient c = bit (c.val = envyIndex N i.val j.val) := by
  simp [BranchInstance.arc, BranchInstance.projection, BranchInstance.forEnvy, bit, Fin.ext_iff,
    envyIndex, degree, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

private theorem columnCases {N : ℕ} (c : Fin (vars N)) :
    (∃ j : StateCoordinate N, c = BranchInstance.forState j) ∨
      ∃ i j : Fin N, c = BranchInstance.forEnvy i j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c
  · obtain ⟨j, rfl⟩ := (stateCode N).surjective k
    exact Or.inl ⟨j, rfl⟩
  · obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact Or.inr ⟨i,j,rfl⟩

private theorem allocationColumn {N : ℕ} (c : Fin (vars N)) (h : c.val < N * N) :
    ∃ i g : Fin N, c = BranchInstance.forState (.inl (i,g)) ∧
      c.val / N = i.val ∧ c.val % N = g.val := by
  let k : Fin (N * N) := ⟨c.val, h⟩
  obtain ⟨⟨i,g⟩, hi⟩ := finProdFinEquiv.surjective k
  have hvc : c = BranchInstance.forState (.inl (i,g)) := by
    apply Fin.ext
    change k.val = (stateCode N (.inl (i,g))).val
    simp [← hi, stateCode]
  have hd : k.divNat = i := by rw [← hi]; exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,g))
  have hm : k.modNat = g := by rw [← hi]; exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,g))
  exact ⟨i, g, hvc, congrArg Fin.val hd, congrArg Fin.val hm⟩

private theorem cellRowSum {N : ℕ} (c : Fin (vars N)) (i : Fin N) (f : Fin N → ℚ) :
    (∑ g, f g * bit (c.val = (stateCode N (.inl (i,g))).val)) =
      if h : c.val < N * N then f ((⟨c.val, h⟩ : Fin (N*N)).modNat) * bit (c.val / N = i.val)
      else 0 := by
  classical
  by_cases h : c.val < N * N
  · rw [dif_pos h]
    obtain ⟨a, b, hc, ha, hb⟩ := allocationColumn c h
    have hg : (⟨c.val, h⟩ : Fin (N * N)).modNat = b := Fin.ext hb
    rw [hg, ha]
    have he (g : Fin N) :
        (c.val = (stateCode N (.inl (i,g))).val) ↔ a = i ∧ b = g := by
      rw [hc]
      change (stateCode N (.inl (a,b))).val = (stateCode N (.inl (i,g))).val ↔ _
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq]
    simp_rw [he]
    by_cases hAI : a = i
    · simp [bit, hAI, ← Fin.ext_iff, mul_ite, Finset.sum_ite_eq']
    · simp [bit, hAI, ← Fin.ext_iff]
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro g _
    have ht := (allocationAddress i g).2.1
    have hn : c.val ≠ (stateCode N (.inl (i,g))).val := by
      intro he
      exact h (he ▸ ht)
    simp [bit, hn]

private theorem cellColumnSum {N : ℕ} (c : Fin (vars N)) (g : Fin N) :
    (∑ i : Fin N, bit (c.val = (stateCode N (.inl (i,g))).val)) =
      bit (c.val < N * N ∧ c.val % N = g.val) := by
  classical
  by_cases h : c.val < N * N
  · obtain ⟨a, b, hc, _, hb⟩ := allocationColumn c h
    have he (i : Fin N) :
        (c.val = (stateCode N (.inl (i,g))).val) ↔ a = i ∧ b = g := by
      rw [hc]
      change (stateCode N (.inl (a,b))).val = (stateCode N (.inl (i,g))).val ↔ _
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Prod.mk.injEq]
    simp_rw [he]
    by_cases hBG : b = g
    · simp [bit, h, hb, hBG, ← Fin.ext_iff, Finset.sum_ite_eq']
    · simp [bit, h, hb, hBG, ← Fin.ext_iff]
  · simp only [bit, h, false_and, ite_false]
    apply Finset.sum_eq_zero
    intro i _
    have ht := (allocationAddress i g).2.1
    have hne : c.val ≠ (stateCode N (.inl (i,g))).val := by
      intro he
      exact h (he ▸ ht)
    simp [hne]

private theorem arcAddress {N : ℕ} (a b : Fin N) :
    let k := (BranchInstance.forEnvy a b).val
    k = envyIndex N a.val b.val ∧ degree N ≤ k ∧
      (k - degree N) / N = a.val ∧ (k - degree N) % N = b.val := by
  let j : Fin (N*N) := finProdFinEquiv (a,b)
  have hj : (BranchInstance.forEnvy a b).val = degree N + j.val := rfl
  have haddr : j.val = N * a.val + b.val := by
    simpa [j, Nat.add_comm, Nat.mul_comm] using finProdFinEquiv_apply_val (a,b)
  have hd : j.divNat = a := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a,b))
  have hm : j.modNat = b := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a,b))
  have hdiv : j.val / N = a.val := congrArg Fin.val hd
  have hmod : j.val % N = b.val := congrArg Fin.val hm
  simp only [hj, Nat.add_sub_cancel_left, hdiv, hmod, and_true, true_and]
  rw [haddr]
  exact ⟨rfl, Nat.le_add_right _ _⟩

private theorem arcAddress_injective {N : ℕ} (a b i j : Fin N) :
    envyIndex N a.val b.val = envyIndex N i.val j.val ↔ a = i ∧ b = j := by
  rw [← (arcAddress a b).1, ← (arcAddress i j).1, ← Fin.ext_iff]
  change (finProdFinEquiv (a,b)).natAdd (degree N) =
    (finProdFinEquiv (i,j)).natAdd (degree N) ↔ _
  rw [Fin.natAdd_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private theorem arcOutSum {N : ℕ} (c : Fin (vars N)) (i : Fin N) :
    (∑ j : Fin N, bit (c.val = envyIndex N i.val j.val)) =
      bit (degree N ≤ c.val ∧ (c.val - degree N) / N = i.val) := by
  classical
  rcases columnCases c with ⟨k,rfl⟩ | ⟨a,b,rfl⟩
  · have hk : (BranchInstance.forState k).val < degree N := (stateCode N k).isLt
    have he (j : Fin N) : ((BranchInstance.forState k).val = envyIndex N i.val j.val) ↔ False := by
      have h := (arcAddress i j).2.1
      rw [(arcAddress i j).1] at h
      exact ⟨fun he => (not_lt_of_ge h) (he ▸ hk), False.elim⟩
    simp [bit, he, not_le.mpr hk]
  · obtain ⟨hval,hK,hA,_⟩ := arcAddress a b
    simp_rw [hval, arcAddress_injective]
    rw [← hval, hA]
    by_cases hAI : a = i
    · subst i
      simp [bit, hK]
    · simp [bit, hAI, hK, ← Fin.ext_iff]

private theorem arcInSum {N : ℕ} (c : Fin (vars N)) (i : Fin N) :
    (∑ j : Fin N, bit (c.val = envyIndex N j.val i.val)) =
      bit (degree N ≤ c.val ∧ (c.val - degree N) % N = i.val) := by
  classical
  rcases columnCases c with ⟨k,rfl⟩ | ⟨a,b,rfl⟩
  · have hk : (BranchInstance.forState k).val < degree N := (stateCode N k).isLt
    have he (j : Fin N) : ((BranchInstance.forState k).val = envyIndex N j.val i.val) ↔ False := by
      have h := (arcAddress j i).2.1
      rw [(arcAddress j i).1] at h
      exact ⟨fun he => (not_lt_of_ge h) (he ▸ hk), False.elim⟩
    simp [bit, he, not_le.mpr hk]
  · obtain ⟨hval,hK,_,hB⟩ := arcAddress a b
    simp_rw [hval, arcAddress_injective]
    rw [← hval, hB]
    by_cases hBI : b = i
    · subst i
      simp [bit, hK]
    · simp [bit, hBI, hK, ← Fin.ext_iff]

private theorem aCoeff_exact {N : ℕ} (a : PacketData N) (j : StateCoordinate N)
    (c : Fin (vars N)) (source : Word → Word) (k l : Word → ℕ) (t : Word)
    (hs : source t = a.word) (hk : k t = (stateCode N j).val) (hl : l t = c.val) :
    aCoeff source k l t = rat ((BranchInstance.raw a.v a.P j).coefficient c) := by
  have hz : size a.word = N := by simp only [PacketData.word, size_packet]
  classical
  rcases j with ⟨i,g⟩ | (i | (g | i))
  · obtain ⟨_, _, hknd, ha, hg⟩ := allocationAddress i g
    have hv := valuationAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) t source
      (fun t => actor (size (source t)) (k t)) (fun t => item (size (source t)) (k t))
      i g hs (by rw [hs,hz,hk,ha]) (by rw [hs,hz,hk,hg])
    simp only [aCoeff, hs, hz, hk, hl, hknd, ha, hg, Nat.reduceEqDiff, ite_true, ite_false,
      hv, indicator_eq, run_rat, Op.eval, BranchInstance.raw, RationalAffine.shift,
      BranchInstance.minus, BranchInstance.plus, RationalAffine.neg, BranchInstance.scale,
      BranchInstance.alloc, BranchInstance.row, BranchInstance.col, BranchInstance.weight,
      stateProjection, (rowAddress i).1, (columnAddress g).1, (weightAddress i).1]
    apply congrArg rat
    have hh : bit ((stateCode N (.inl (i,g))).val = c.val) =
        bit (c.val = (stateCode N (.inl (i,g))).val) := by
      congr 1
      exact propext eq_comm
    rw [hh]
    ring
  · obtain ⟨_,hknd,ha⟩ := rowAddress i
    have ht := cellRowSum c i (fun _ => 1)
    have hsum : (∑ g : Fin N, bit (c.val = (stateCode N (.inl (i,g))).val)) =
        bit (c.val < N * N ∧ c.val / N = i.val) := by
      by_cases h : c.val < N * N
      · by_cases hI : c.val / N = i.val <;>
          simpa only [bit, h, hI, dite_true, one_mul, true_and, ite_false, ite_true] using ht
      · simpa only [bit, h, dite_false, one_mul, false_and, ite_false] using ht
    simp only [aCoeff, hs, hz, hk, hl, hknd, ha, Nat.reduceEqDiff, ite_true, ite_false,
      indicator_eq, run_rat, Op.eval, BranchInstance.raw, RationalAffine.shift, BranchInstance.plus,
      BranchInstance.row, BranchInstance.alloc, BranchInstance.sumForms, stateProjection, hsum]
    congr 2
    exact congrArg bit (propext eq_comm)
  · obtain ⟨_,hknd,ha⟩ := columnAddress g
    simp only [aCoeff, hs, hz, hk, hl, hknd, ha, Nat.reduceEqDiff, ite_true, ite_false,
      indicator_eq, run_rat, Op.eval, BranchInstance.raw, RationalAffine.shift, BranchInstance.plus,
      BranchInstance.col, BranchInstance.alloc, BranchInstance.sumForms, stateProjection, cellColumnSum]
    congr 2
    exact congrArg bit (propext eq_comm)
  · obtain ⟨_,hknd,ha⟩ := weightAddress i
    simp only [aCoeff, hs, hz, hk, hl, hknd, ha, Nat.reduceEqDiff, ite_true, ite_false,
      indicator_eq, run_rat, Op.eval, BranchInstance.raw, BranchInstance.minus, BranchInstance.plus,
      RationalAffine.neg, BranchInstance.weight, BranchInstance.sumForms, stateProjection,
      arcProjection, arcOutSum, arcInSum, degree]
    apply congrArg rat
    have hh : bit ((stateCode N (.inr (.inr (.inr i)))).val = c.val) =
        bit (c.val = (stateCode N (.inr (.inr (.inr i)))).val) := by
      congr 1
      exact propext eq_comm
    rw [hh]
    ring

private theorem eCoeff_exact {N : ℕ} (a : PacketData N) (i j : Fin N)
    (c : Fin (vars N)) (source : Word → Word) (r s l : Word → ℕ) (t : Word)
    (hs : source t = a.word) (hr : r t = i.val) (ht : s t = j.val) (hl : l t = c.val) :
    eCoeff source r s l t = rat ((BranchInstance.envyRaw a.v i j).coefficient c) := by
  have hz : size a.word = N := by simp only [PacketData.word, size_packet]
  by_cases h : c.val < N*N
  · obtain ⟨b, g, _, _, hg⟩ := allocationColumn c h
    have hm : (⟨c.val,h⟩ : Fin (N*N)).modNat = g := Fin.ext hg
    have hv := valuationAt_correct a.v a.δ a.P (a.coord ∘ (stateCode N).symm) t source
      r (fun t => l t % size (source t)) i g hs hr (by rw [hs,hz,hl,hg])
    simp only [eCoeff, hs, hz, hl, hr, ht, h, ite_true, hv, indicator_eq, run_rat, Op.eval,
      BranchInstance.envyRaw, BranchInstance.sumForms, BranchInstance.scale, BranchInstance.minus,
      BranchInstance.plus, RationalAffine.neg, BranchInstance.alloc, stateProjection, ← sub_eq_add_neg,
      mul_sub, Finset.sum_sub_distrib, cellRowSum, dite_true, hm]
  · simp only [eCoeff, hs, hz, hl, h, ite_false, BranchInstance.envyRaw, BranchInstance.sumForms,
      BranchInstance.scale, BranchInstance.minus, BranchInstance.plus, RationalAffine.neg,
      BranchInstance.alloc, stateProjection, ← sub_eq_add_neg, mul_sub, Finset.sum_sub_distrib,
      cellRowSum, dite_false, sub_zero]

theorem programWord_exact {N : ℕ} (a : PacketData N) :
    programWord a.word = block (encodeProgram (BranchInstance.program a)) := by
  classical
  have hsize : size a.word = N := by simp [PacketData.word]
  have hfields (k : Fin (degree N)) :
      low a.word k.val = rat (BranchInstance.low a.δ ((stateCode N).symm k)) ∧
      high a.word k.val = rat (BranchInstance.high a.P ((stateCode N).symm k)) ∧
      aConstant a.word k.val = rat (BranchInstance.raw a.v a.P ((stateCode N).symm k)).constant ∧
      clipRaw a.word k.val = rat ((BranchInstance.raw a.v a.P ((stateCode N).symm k)).eval
        (BranchInstance.pack a)) ∧
      clipSide a.word k.val = BranchInstance.chosen a ((stateCode N).symm k) := by
    have h := clip_fields a ((stateCode N).symm k)
    dsimp only at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  have haConst (k : Fin (degree N)) := (hfields k).2.2.1
  have hlo (k : Fin (degree N)) := (hfields k).1
  have hhi (k : Fin (degree N)) := (hfields k).2.1
  have hside (k : Fin (degree N)) := (hfields k).2.2.2.2
  let L (k : Fin (degree N)) := BranchInstance.low a.δ ((stateCode N).symm k)
  let H (k : Fin (degree N)) := BranchInstance.high a.P ((stateCode N).symm k)
  let R (k : Fin (degree N)) := BranchInstance.raw a.v a.P ((stateCode N).symm k)
  let B (k : Fin (degree N)) := BranchInstance.chosen a ((stateCode N).symm k)
  have hcoeff (k : Fin (degree N)) (c : Fin (vars N)) (queryWord : Word)
      (hk : clipRowCoordinate queryWord = k.val) (hs : coefficientSource queryWord = a.word)
      (hc : coefficientCol queryWord = c.val) :
      aCoeff coefficientSource clipRowCoordinate coefficientCol queryWord = rat ((R k).coefficient c) :=
    aCoeff_exact a ((stateCode N).symm k) c _ _ _ _ hs
      (hk.trans (congrArg Fin.val ((stateCode N).apply_symm_apply k).symm)) hc
  have hrescoeff (k : Fin (degree N)) (c : Fin (vars N)) (queryWord : Word)
      (hk : residualCoordinate queryWord = k.val) (hs : coefficientSource queryWord = a.word)
      (hc : coefficientCol queryWord = c.val) :
      aCoeff coefficientSource residualCoordinate coefficientCol queryWord = rat ((R k).coefficient c) :=
    aCoeff_exact a ((stateCode N).symm k) c _ _ _ _ hs
      (hk.trans (congrArg Fin.val ((stateCode N).apply_symm_apply k).symm)) hc
  have clipConstant (k : Fin (degree N)) (r : Fin 2) :
      clipTerm a.word k.val r.val (aConstant a.word k.val) (low a.word k.val) (high a.word k.val) =
        rat ((branchRegion (B k) (L k) (H k) (R k) r).constant) := by
    rw [haConst, hlo, hhi]
    change clipTerm a.word k.val r.val (rat (R k).constant) (rat (L k)) (rat (H k)) = _
    unfold clipTerm
    rw [show clipSide a.word k.val = B k from hside k]
    cases h : B k <;> fin_cases r <;>
      simp [branchRegion, RationalAffine.shift, RationalAffine.neg, RationalAffine.literal, run_rat,
        Op.eval, sub_eq_add_neg, add_comm]
  have clipCoeff (k : Fin (degree N)) (r : Fin 2) (c : Fin (vars N)) :
      clipTerm a.word k.val r.val (rat ((R k).coefficient c)) (rat 0) (rat 0) =
        rat ((branchRegion (B k) (L k) (H k) (R k) r).coefficient c) := by
    unfold clipTerm
    rw [show clipSide a.word k.val = B k from hside k]
    cases h : B k <;> fin_cases r <;>
      simp [branchRegion, RationalAffine.shift, RationalAffine.neg, RationalAffine.literal, run_rat, Op.eval]
  have resConstant (k : Fin (degree N)) :
      clipValue a.word k.val (aConstant a.word k.val) (low a.word k.val) (high a.word k.val) =
        rat ((branchValue (B k) (L k) (H k) (R k)).constant) := by
    rw [haConst, hlo, hhi]
    change clipValue a.word k.val (rat (R k).constant) (rat (L k)) (rat (H k)) = _
    unfold clipValue
    rw [show clipSide a.word k.val = B k from hside k]
    cases h : B k <;> rfl
  have resCoeff (k : Fin (degree N)) (c : Fin (vars N)) :
      run .sub (indicator (c.val = k.val))
        (clipValue a.word k.val (rat ((R k).coefficient c)) (rat 0) (rat 0)) =
      rat ((BranchInstance.residual a k).coefficient c) := by
    simp only [clipValue, show clipSide a.word k.val = B k from hside k]
    have hProj := stateProjection ((stateCode N).symm k) c
    rw [Equiv.apply_symm_apply] at hProj
    change _ = rat ((BranchInstance.projection (BranchInstance.forState ((stateCode N).symm k))).coefficient c +
      -((branchValue (B k) (L k) (H k) (R k)).coefficient c))
    rw [hProj, indicator_eq]
    cases h : B k <;> simp [branchValue, RationalAffine.literal, run_rat, Op.eval, sub_eq_add_neg]
  have envyCoeff (i j : Fin N) (r : Fin 3) (c : Fin (vars N)) :
      envyTerm a.word i.val j.val r.val (rat ((BranchInstance.envyRaw a.v i j).coefficient c))
        (indicator (c.val = envyIndex N i.val j.val)) =
      rat ((BranchInstance.envyRows a i j r).coefficient c) := by
    have hword : rawEnvy (query a.word i.val j.val) =
        rat ((BranchInstance.envyRaw a.v i j).eval (BranchInstance.pack a)) := by
      rw [BranchNumeric.envyRaw_at_sample, rawEnvy_exact]
      rfl
    simp only [envyTerm, hword, RationalWordOrderFP.nonneg_exact, BranchInstance.envyRows]
    by_cases h : 0 ≤ (BranchInstance.envyRaw a.v i j).eval (BranchInstance.pack a)
    all_goals
      fin_cases r <;> simp [h, neg, indicator_eq, arcProjection, RationalAffine.neg,
        BranchInstance.minus, BranchInstance.plus, RationalAffine.literal, run_rat, Op.eval, sub_eq_add_neg]
  have envyConstant (i j : Fin N) (r : Fin 3) :
      (BranchInstance.envyRows a i j r).constant = 0 := by
    have hz : (BranchInstance.envyRaw a.v i j).constant = 0 := by
      simp [BranchInstance.envyRaw, BranchInstance.sumForms, BranchInstance.scale, BranchInstance.minus,
        BranchInstance.plus, BranchInstance.alloc, BranchInstance.projection, RationalAffine.neg]
    unfold BranchInstance.envyRows
    split_ifs <;> simp_all [BranchInstance.minus, BranchInstance.plus, BranchInstance.arc,
      BranchInstance.projection, RationalAffine.literal, RationalAffine.neg]
  have hqueries (r c : ℕ) :
      coefficientSource (child (child a.word r) c) = a.word ∧
      coefficientRow (child (child a.word r) c) = r ∧
      coefficientCol (child (child a.word r) c) = c := by
    simp [coefficientSource, coefficientRow, coefficientCol, child, idx]
  have hsingle (r : ℕ) : pairFst (child a.word r) = a.word ∧ idx (child a.word r) = r := by
    simp [child, idx]
  let rows := codeResidualRow (baseRows N) (degree N)
  let regs := BranchInstance.regionCode N
  have rA (i : Fin (baseRows N)) : (rows (.inl i)).val = i.val := by
    simp [rows, codeResidualRow, finSumFinEquiv]
  have rB (i : Fin (degree N)) : (rows (.inr (.inl i))).val = baseRows N + i.val := by
    simp [rows, codeResidualRow, finSumFinEquiv, Nat.add_comm]
  have rC (i : Fin (degree N)) :
      (rows (.inr (.inr i))).val = baseRows N + degree N + i.val := by
    simp [rows, codeResidualRow, finSumFinEquiv, Nat.add_comm, Nat.add_assoc] <;> omega
  have rClip (k : Fin (degree N)) (r : Fin 2) :
      (regs (.inl (k,r))).val = degree N * 0 + 2 * k.val + r.val := by
    simp [regs, BranchInstance.regionCode, finSumFinEquiv, finProdFinEquiv_apply_val, Nat.add_comm]
  have rEnvy (e : Fin (N*N)) (r : Fin 3) :
      (regs (.inr (e,r))).val = degree N * 2 + (3 * e.val + r.val) := by
    simp [regs, BranchInstance.regionCode, finSumFinEquiv, finProdFinEquiv_apply_val,
      Nat.add_comm, Nat.add_assoc, Nat.mul_comm, degree] <;> ring
  unfold programWord
  apply table_agrees _ _ _ _ _ _ (BranchInstance.program a)
  · rw [hsize]
  · rw [hsize]
  · intro row col
    obtain ⟨i, rfl⟩ := rows.surjective row
    rcases i with i | i | i
    · obtain ⟨part, rfl⟩ := regs.surjective i
      rcases part with ⟨k,r⟩ | ⟨e,r⟩
      · let p := rows (.inl (regs (.inl (k,r))))
        have hrow : p.val = 2 * k.val + r.val := by simp only [p, rA, rClip, mul_zero, zero_add]
        have hClip : p.val < degree N * 2 := by
          have hk : k.val < degree N := k.isLt
          have hr : r.val < 2 := r.isLt
          omega
        have hBase : p.val < baseRows N := (regs (.inl (k,r))).isLt
        have hK : p.val / 2 = k.val := by have := r.isLt; omega
        have hR : p.val % 2 = r.val := by have := r.isLt; omega
        refine Fin.lastCases ?_ (fun j => ?_) col
        · rcases hqueries p.val (vars N) with ⟨hs,hr,hj⟩
          change matrixWord (child (child a.word p.val) (vars N)) =
            rat ((BranchInstance.program a).A p (Fin.last (vars N)))
          have hleft : matrixWord (child (child a.word p.val) (vars N)) = rat 0 := by
            simp only [matrixWord, hs, hr, hj, hsize, hBase, if_pos rfl, ite_true]
          rw [hleft]
          simp only [BranchInstance.program, nearProgram, p, rows, Equiv.symm_apply_apply,
            Fin.lastCases_last]
        · rcases hqueries p.val j.val with ⟨hs,hr,hj⟩
          have hjN : j.val ≠ vars N := j.isLt.ne
          have hkQuery : clipRowCoordinate (child (child a.word p.val) j.val) = k.val :=
            by rw [clipRowCoordinate, hr, hK]
          have hA := hcoeff k j _ hkQuery hs hj
          change matrixWord (child (child a.word p.val) j.val) =
            rat ((BranchInstance.program a).A p j.castSucc)
          simp only [matrixWord, hs, hr, hj, hsize, hjN, ite_false, affineCoefficient,
            hClip, ite_true, hR, hkQuery, hA, clipCoeff, BranchInstance.program, nearProgram,
            p, rows, regs, Equiv.symm_apply_apply, BranchInstance.region, Fin.lastCases_castSucc,
            B, L, H, R]
      · let p := rows (.inl (regs (.inr (e,r))))
        have hrow : p.val = degree N * 2 + (3*e.val + r.val) := by simp only [p, rA, rEnvy]
        have hClip : ¬ p.val < degree N * 2 := by omega
        have hBase : p.val < baseRows N := (regs (.inr (e,r))).isLt
        have hE : (p.val - degree N * 2) / 3 = e.val := by have := r.isLt; omega
        have hR : (p.val - degree N * 2) % 3 = r.val := by have := r.isLt; omega
        refine Fin.lastCases ?_ (fun j => ?_) col
        · rcases hqueries p.val (vars N) with ⟨hs,hr,hj⟩
          change matrixWord (child (child a.word p.val) (vars N)) =
            rat ((BranchInstance.program a).A p (Fin.last (vars N)))
          have hleft : matrixWord (child (child a.word p.val) (vars N)) = rat 0 := by
            simp only [matrixWord, hs, hr, hj, hsize, hBase, if_pos rfl, ite_true]
          rw [hleft]
          simp only [BranchInstance.program, nearProgram, p, rows, Equiv.symm_apply_apply,
            Fin.lastCases_last]
        · rcases hqueries p.val j.val with ⟨hs,hr,hj⟩
          have hjN : j.val ≠ vars N := j.isLt.ne
          have hIndex : envyRowEdge (child (child a.word p.val) j.val) = e.val := by
            rw [envyRowEdge, hr, hs, hsize, hE]
          have hi : envyRowAgent (child (child a.word p.val) j.val) = e.divNat.val := by
            rw [envyRowAgent, hIndex, hs, hsize]; rfl
          have ht : envyRowTarget (child (child a.word p.val) j.val) = e.modNat.val := by
            rw [envyRowTarget, hIndex, hs, hsize]; rfl
          have hA := eCoeff_exact a e.divNat e.modNat j _ _ _ _ _ hs hi ht hj
          change matrixWord (child (child a.word p.val) j.val) =
            rat ((BranchInstance.program a).A p j.castSucc)
          simp only [matrixWord, hs, hr, hj, hsize, hjN, ite_false, affineCoefficient,
            hClip, hBase, ite_true, hR, hi, ht, hA, envyCoeff, BranchInstance.program, nearProgram,
            p, rows, regs, Equiv.symm_apply_apply, BranchInstance.region, Fin.lastCases_castSucc]
    · let p := rows (.inr (.inl i))
      have hrow : p.val = baseRows N + i.val := rB i
      have hClip : ¬ p.val < degree N * 2 := by unfold baseRows at hrow; omega
      have hBase : ¬ p.val < baseRows N := by omega
      have hPos : p.val < baseRows N + degree N := by have := i.isLt; omega
      have hI : (p.val - baseRows N) % degree N = i.val := by
        rw [hrow, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt i.isLt]
      refine Fin.lastCases ?_ (fun j => ?_) col
      · rcases hqueries p.val (vars N) with ⟨hs,hr,hj⟩
        change matrixWord (child (child a.word p.val) (vars N)) =
          rat ((BranchInstance.program a).A p (Fin.last (vars N)))
        have hleft : matrixWord (child (child a.word p.val) (vars N)) = rat (-1) := by
          simp only [matrixWord, hs, hr, hj, hsize, hBase, if_pos rfl, ite_false, ite_true]
        rw [hleft]
        simp only [BranchInstance.program, nearProgram, p, rows, Equiv.symm_apply_apply,
          Fin.lastCases_last]
      · rcases hqueries p.val j.val with ⟨hs,hr,hj⟩
        have hIndex : residualCoordinate (child (child a.word p.val) j.val) = i.val := by
          rw [residualCoordinate, hr, hs, hsize, hI]
        have hA := hrescoeff i j _ hIndex hs hj
        change matrixWord (child (child a.word p.val) j.val) =
          rat ((BranchInstance.program a).A p j.castSucc)
        simp only [matrixWord, hs, hr, hj, hsize, j.isLt.ne, ite_false, affineCoefficient,
          hClip, hBase, hPos, ite_true, hIndex, hA, resCoeff, BranchInstance.program, nearProgram,
          p, rows, Equiv.symm_apply_apply, Fin.lastCases_castSucc]
    · let p := rows (.inr (.inr i))
      have hrow : p.val = baseRows N + degree N + i.val := rC i
      have hClip : ¬ p.val < degree N * 2 := by unfold baseRows at hrow; omega
      have hBase : ¬ p.val < baseRows N := by omega
      have hPos : ¬ p.val < baseRows N + degree N := by omega
      have hI : (p.val - baseRows N) % degree N = i.val := by
        rw [hrow, Nat.add_assoc, Nat.add_sub_cancel_left,
          Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      refine Fin.lastCases ?_ (fun j => ?_) col
      · rcases hqueries p.val (vars N) with ⟨hs,hr,hj⟩
        change matrixWord (child (child a.word p.val) (vars N)) =
          rat ((BranchInstance.program a).A p (Fin.last (vars N)))
        have hleft : matrixWord (child (child a.word p.val) (vars N)) = rat (-1) := by
          simp only [matrixWord, hs, hr, hj, hsize, hBase, if_pos rfl, ite_false, ite_true]
        rw [hleft]
        simp only [BranchInstance.program, nearProgram, p, rows, Equiv.symm_apply_apply,
          Fin.lastCases_last]
      · rcases hqueries p.val j.val with ⟨hs,hr,hj⟩
        have hIndex : residualCoordinate (child (child a.word p.val) j.val) = i.val := by
          rw [residualCoordinate, hr, hs, hsize, hI]
        have hA := hrescoeff i j _ hIndex hs hj
        change matrixWord (child (child a.word p.val) j.val) =
          rat ((BranchInstance.program a).A p j.castSucc)
        simp only [matrixWord, hs, hr, hj, hsize, j.isLt.ne, ite_false, affineCoefficient,
          hClip, hBase, hPos, hIndex, hA, resCoeff, BranchInstance.program, nearProgram,
          p, rows, Equiv.symm_apply_apply, Fin.lastCases_castSucc, neg, run_rat, Op.eval,
          RationalAffine.neg, zero_sub]
  · intro row
    obtain ⟨i,rfl⟩ := rows.surjective row
    rcases i with i | i | i
    · obtain ⟨part,rfl⟩ := regs.surjective i
      rcases part with ⟨k,r⟩ | ⟨e,r⟩
      · let p := rows (.inl (regs (.inl (k,r))))
        rcases hsingle p.val with ⟨hs,hr⟩
        have hrow : p.val = 2 * k.val + r.val := by simp only [p, rA, rClip, mul_zero, zero_add]
        have hClip : p.val < degree N * 2 := by
          have hk : k.val < degree N := k.isLt
          have hr : r.val < 2 := r.isLt
          omega
        have hK : p.val / 2 = k.val := by have := r.isLt; omega
        have hR : p.val % 2 = r.val := by have := r.isLt; omega
        change rhsWord (child a.word p.val) = rat ((BranchInstance.program a).b p)
        simp only [rhsWord, hs, hr, hsize, hClip, ite_true, hK, hR, clipConstant, neg, run_rat, Op.eval,
          zero_sub, BranchInstance.program, nearProgram, p, rows, regs, Equiv.symm_apply_apply,
          BranchInstance.region, B, L, H, R]
      · let p := rows (.inl (regs (.inr (e,r))))
        rcases hsingle p.val with ⟨hs,hr⟩
        have hrow : p.val = degree N * 2 + (3*e.val + r.val) := by simp only [p, rA, rEnvy]
        have hClip : ¬ p.val < degree N * 2 := by omega
        have hBase : p.val < baseRows N := (regs (.inr (e,r))).isLt
        change rhsWord (child a.word p.val) = rat ((BranchInstance.program a).b p)
        simp only [rhsWord, hs, hr, hsize, hClip, hBase, ite_true, ite_false, BranchInstance.program,
          nearProgram, p, rows, regs, Equiv.symm_apply_apply, BranchInstance.region, envyConstant, neg_zero]
    · let p := rows (.inr (.inl i))
      rcases hsingle p.val with ⟨hs,hr⟩
      have hrow : p.val = baseRows N + i.val := rB i
      have hClip : ¬ p.val < degree N * 2 := by unfold baseRows at hrow; omega
      have hBase : ¬ p.val < baseRows N := by omega
      have hPos : p.val < baseRows N + degree N := by have := i.isLt; omega
      have hI : (p.val - baseRows N) % degree N = i.val := by
        rw [hrow, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt i.isLt]
      change rhsWord (child a.word p.val) = rat ((BranchInstance.program a).b p)
      simp only [rhsWord, hs, hr, hsize, hClip, hBase, hPos, ite_true, ite_false, hI, resConstant,
        BranchInstance.program, nearProgram, p, rows, Equiv.symm_apply_apply, BranchInstance.residual,
        BranchInstance.minus, BranchInstance.plus, BranchInstance.projection, RationalAffine.neg,
        zero_add, neg_neg, B, L, H, R]
    · let p := rows (.inr (.inr i))
      rcases hsingle p.val with ⟨hs,hr⟩
      have hrow : p.val = baseRows N + degree N + i.val := rC i
      have hClip : ¬ p.val < degree N * 2 := by unfold baseRows at hrow; omega
      have hBase : ¬ p.val < baseRows N := by omega
      have hPos : ¬ p.val < baseRows N + degree N := by omega
      have hI : (p.val - baseRows N) % degree N = i.val := by
        rw [hrow, Nat.add_assoc, Nat.add_sub_cancel_left,
          Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      change rhsWord (child a.word p.val) = rat ((BranchInstance.program a).b p)
      simp only [rhsWord, hs, hr, hsize, hClip, hBase, hPos, ite_false, hI, resConstant, neg, run_rat,
        Op.eval, zero_sub, BranchInstance.program, nearProgram, p, rows, Equiv.symm_apply_apply,
        BranchInstance.residual, BranchInstance.minus, BranchInstance.plus, BranchInstance.projection,
        RationalAffine.neg, zero_add, neg_neg, B, L, H, R]
  · intro col
    refine Fin.lastCases ?_ (fun i => ?_) col
    · simp [objectiveWord, child, idx, hsize, BranchInstance.program, nearProgram, residualObjective,
        vars, degree]
      rfl
    · have hi : i.val ≠ vars N := Nat.ne_of_lt i.isLt
      simp [objectiveWord, child, idx, hsize, hi, BranchInstance.program, nearProgram,
        residualObjective, Fin.ext_iff, vars, degree, BranchInstance.variableCount]
      rfl

end FairDivision.FE.MixedManna.DivisibleMembership.BranchWords
