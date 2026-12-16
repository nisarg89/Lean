import SantaClaus.Gap.PlanAccess

/-! The two source formats use a single matrix reader. -/
noncomputable section
namespace SantaClaus
open Complexity FFE

structure Packed (x : GapSource) (k : ℕ) (A : MatrixPlan) : Prop where
  geometry : A.Correct
  stages : NeZero A.J
  selections : gapYes x ↔ A.Satisfiable k
  counts : ∀ i < A.J, A.count i ≤ 2^(8*x.H)
  shape : (x.d = 3 ∧ A.J = 2*paddedLists x.K ∧ A.d = paddedLists x.K) ∨
    (x.d = 4 ∧ A.J = x.K ∧ A.d = x.K^2)

namespace ListData

def selectPlan (r : ListData) (k cap : ℕ) :=
  if r.d = 3 then r.equalityPlan k cap else r.xorPlan k

theorem Computable.select_fp {r : Word → ListData} (h : Computable r) (e : Alphabet)
    {k cap : Word → ℕ} (hk : UnaryFn k) (hc : UnaryFn cap) :
    MatrixPlan.Computable e (fun w => (r w).selectPlan (k w) (cap w)) := by
  exact MatrixPlan.Computable.branch (FPPred.eq h.mode (UnaryFn.const 3))
    (h.equalityPlan_fp e hk hc) (h.xorPlan_fp e hk)

variable {x : GapSource} {r : ListData} (hr : r.Fits x) (hv : GapValid x)
    {k cap : ℕ}

include hr hv

private theorem original_count {i : ℕ} (hi : i < r.K) : r.count i ≤ 2^(8*x.H) := by
  let j : Fin x.K := ⟨i,by rwa [hr.lists] at hi⟩
  change r.count j ≤ _
  rw [hr.count]
  exact (hv.2.2.1 j).2.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Fits.plan_eq (hd : x.d = 3) (hh : x.K^2 ≤ x.H)
    (hu : roundQuotient (4*x.H) (paddedLists x.K) ≤ paddedLists x.K * k)
    (hb : paddedLists x.K * roundQuotient (4*x.H) (paddedLists x.K) ≤ 8*x.H)
    (hc : 2^(8*x.H) ≤ cap) :
    Packed x k (r.selectPlan k cap) := by
  have h := hr.validWires hv hd hh
  have hq : r.q = paddedLists x.K := by rw [q,hr.lists]
  have hw : r.blockSize ≤ r.q*k := by rwa [blockSize,hr.budget,hq]
  have hn : 2^r.bitsPerAux ≤ 2^(8*x.H) := by
    apply Nat.pow_le_pow_right (by decide)
    rwa [bitsPerAux,blockSize,hr.budget,hq]
  rw [selectPlan,hr.mode,ite_eq_left hd]
  refine ⟨equality_correct h k cap,⟨(Nat.mul_pos (by decide : 0 < 2) h.qpos).ne'⟩,
    (hr.equality_iff hd).trans (wire_satisfiable h hw (hn.trans hc)).symm,?_,
    .inl ⟨hd,congrArg (2*·) hq,hq⟩⟩
  intro i _
  change r.wireCount cap i ≤ _
  unfold wireCount
  split
  · exact original_count hr hv (by assumption)
  · split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact (min_le_left _ _).trans hn

theorem Fits.plan_xor (hd : x.d = 4) (hu : x.K*x.H ≤ (x.K^2)^2*k) :
    Packed x k (r.selectPlan k cap) := by
  have hk : 0 < r.K := by rw [hr.lists]; exact hv.1
  rw [selectPlan,hr.mode,ite_eq_right (by omega)]
  refine ⟨xor_correct r k hk,⟨hk.ne'⟩,hr.xor_iff hv hd ?_,
    (fun _ hi => original_count hr hv hi),.inr ⟨hd,hr.lists,?_⟩⟩
  · rwa [hr.lists, hr.budget]
  · exact congrArg (·^2) hr.lists

end ListData
end SantaClaus
