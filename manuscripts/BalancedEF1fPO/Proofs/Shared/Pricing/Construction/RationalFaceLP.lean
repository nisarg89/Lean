import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Faces
import Lax109476Proofs.SolverOutputBounds
import Lax109476Proofs.Certificates

/-! The rational feasibility system for envy-freeness on a fixed assignment-polytope face. -/

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval

open Lax109476.LinearProgram Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding

abbrev EFRow (n m : ℕ) := QuotaRow n m ⊕ (QuotaRow n m ⊕ (Fin n × Fin n))

def quotaCoeff {K : Type*} [Field K] {n m : ℕ} (r : QuotaRow n m) (j : Fin n × Fin m) : K :=
  match r with
  | .inl (i,g) => if j.1 = i then (if j.2 = g then -1 else 0) else 0
  | .inr (.inl (.inl g)) => if j.2 = g then 1 else 0
  | .inr (.inl (.inr g)) => if j.2 = g then -1 else 0
  | .inr (.inr (.inl i)) => if j.1 = i then 1 else 0
  | .inr (.inr (.inr i)) => if j.1 = i then -1 else 0

def faceCoeff {K : Type*} [Field K] {n m : ℕ} (v : Fin n → Fin m → K)
    (J : Finset (QuotaRow n m)) (r : EFRow n m) (j : Fin n × Fin m) : K :=
  match r with
  | .inl r => quotaCoeff r j
  | .inr (.inl r) => if r ∈ J then -quotaCoeff r j else 0
  | .inr (.inr (i,k)) => (if j.1 = k then v i j.2 else 0) - (if j.1 = i then v i j.2 else 0)

def faceRight {K : Type*} [Field K] {n m : ℕ} (lo hi : K)
    (J : Finset (QuotaRow n m)) (r : EFRow n m) : K :=
  match r with
  | .inl r => quotaRhs lo hi r
  | .inr (.inl r) => if r ∈ J then -quotaRhs lo hi r else 0
  | .inr (.inr _) => 0

def flat {K : Type*} {n m : ℕ} (v : Fin n → Fin m → K) (j : Fin (n*m)) :=
  v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

noncomputable def faceProgram {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (J : Finset (QuotaRow n m)) :
    Program ℚ (Fintype.card (EFRow n m)) (n*m) where
  A r j := faceCoeff v J ((Fintype.equivFin (EFRow n m)).symm r) (finProdFinEquiv.symm j)
  b r := faceRight lo hi J ((Fintype.equivFin (EFRow n m)).symm r)
  c _ := 0

theorem quotaCoeff_eval {n m : ℕ} (r : QuotaRow n m) (x : Fin n → Fin m → ℝ) :
    (∑ j : Fin n × Fin m, quotaCoeff r j * x j.1 j.2) = quotaRow r x := by
  classical
  have hentry (i : Fin n) (g : Fin m) : entryForm i g x = x i g := rfl
  rw [Fintype.sum_prod_type]
  rcases r with ⟨i,g⟩ | ((g | g) | (i | i))
  all_goals simp [quotaCoeff,quotaRow,hentry,ite_mul,Finset.sum_ite_eq',Finset.sum_neg_distrib]

theorem faceProgram_feasible {n m : ℕ} (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (J : Finset (QuotaRow n m))
    (x : Fin n → Fin m → ℝ) :
    PrimalFeasible (Lax109476.RationalCertificates.toReal (faceProgram lo hi v J)) (flat x) ↔
    FractionalFeasible lo hi x ∧ (∀ r ∈ J, quotaRow r x = quotaRhs (lo:ℝ) (hi:ℝ) r) ∧
      IsDivisibleEF (toReal v) x := by
  classical
  let e := Fintype.equivFin (EFRow n m)
  let P := faceProgram lo hi v J
  have castq (r : QuotaRow n m) (j : Fin n × Fin m) :
      ((quotaCoeff r j : ℚ):ℝ) = quotaCoeff r j := by
    rcases r with ⟨i,g⟩ | ((g | g) | (i | i)) <;> simp only [quotaCoeff] <;> split_ifs <;> norm_num
  have castr (r : QuotaRow n m) : ((quotaRhs lo hi r : ℚ):ℝ) = quotaRhs (lo:ℝ) (hi:ℝ) r := by
    rcases r with ⟨i,g⟩ | ((g | g) | (i | i)) <;> simp [quotaRhs]
  have castA (r : EFRow n m) (j : Fin n × Fin m) :
      ((faceCoeff v J r j : ℚ):ℝ) = faceCoeff (toReal v) J r j := by
    rcases r with r | (r | ⟨i,k⟩)
    · exact castq r j
    · simp only [faceCoeff]; split_ifs <;> simp [castq]
    · simp only [faceCoeff]; split_ifs <;> simp [toReal]
  have castb (r : EFRow n m) : ((faceRight lo hi J r : ℚ):ℝ) = faceRight (lo:ℝ) (hi:ℝ) J r := by
    rcases r with r | (r | ⟨i,k⟩)
    · exact castr r
    · simp only [faceRight]; split_ifs <;> simp [castr]
    · simp [faceRight]
  have he (r : EFRow n m) : rowValue (Lax109476.RationalCertificates.toReal P) (flat x) (e r) =
      ∑ j : Fin n × Fin m, faceCoeff (toReal v) J r j * x j.1 j.2 := by
    unfold rowValue
    rw [← finProdFinEquiv.sum_comp (fun j : Fin (n*m) => (Lax109476.RationalCertificates.toReal P).A (e r) j * flat x j)]
    apply Finset.sum_congr rfl
    intro j _
    change ((faceCoeff v J (e.symm (e r)) (finProdFinEquiv.symm (finProdFinEquiv j)) : ℚ):ℝ) * x (finProdFinEquiv.symm (finProdFinEquiv j)).1 (finProdFinEquiv.symm (finProdFinEquiv j)).2 = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,castA]
  have hright (r : EFRow n m) : (Lax109476.RationalCertificates.toReal P).b (e r) = faceRight (lo:ℝ) (hi:ℝ) J r := by
    simp [P,e,Lax109476.RationalCertificates.toReal,faceProgram,castb]
  have henv (i k : Fin n) :
      (∑ j : Fin n × Fin m, faceCoeff (toReal v) J (.inr (.inr (i,k))) j * x j.1 j.2) =
        (∑ g, x k g * toReal v i g) - fractionalValue (toReal v) x i := by
    rw [Fintype.sum_prod_type]
    simp only [faceCoeff, sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,fractionalValue]
    simp [mul_comm]
  constructor
  · intro h
    have rows (r : EFRow n m) : (∑ j : Fin n × Fin m, faceCoeff (toReal v) J r j * x j.1 j.2) ≤ faceRight (lo:ℝ) (hi:ℝ) J r := by
      rw [← he,← hright]
      exact h.2 (e r)
    have hfeas : Optimization.LexicographicActiveRows.Feasible (quotaRow (K := ℝ)) (quotaRhs (lo:ℝ) (hi:ℝ)) x := by
      intro r
      simpa only [faceCoeff,faceRight,quotaCoeff_eval] using rows (.inl r)
    refine ⟨(quotaRows_feasible _ _ _).2 hfeas,?_,?_⟩
    · intro r hr
      have hh := rows (.inr (.inl r))
      simp only [faceCoeff,faceRight,if_pos hr,neg_mul,Finset.sum_neg_distrib,quotaCoeff_eval] at hh
      exact le_antisymm (hfeas r) (neg_le_neg_iff.mp hh)
    · intro i k
      have hh := rows (.inr (.inr (i,k)))
      rw [henv] at hh
      exact sub_nonpos.mp hh
  · rintro ⟨hpos,hface,hef⟩
    refine ⟨fun j => hpos.1 _ _,?_⟩
    intro k
    obtain ⟨r,rfl⟩ := e.surjective k
    change rowValue (Lax109476.RationalCertificates.toReal P) (flat x) (e r) ≤ (Lax109476.RationalCertificates.toReal P).b (e r)
    rw [he,hright]
    rcases r with r | (r | ⟨i,k⟩)
    · simpa only [faceCoeff,faceRight,quotaCoeff_eval] using (quotaRows_feasible _ _ _).1 hpos r
    · by_cases hr : r ∈ J
      · simp [faceCoeff,faceRight,hr,quotaCoeff_eval,hface r hr,Finset.sum_neg_distrib]
      · simp [faceCoeff,faceRight,hr]
    · rw [henv]
      exact sub_nonpos.mpr (hef i k)

theorem small_feasible_vector {a b : ℕ} (P : Program ℚ a b)
    (hf : IsFeasible (Lax109476.RationalCertificates.toReal P)) :
    ∃ z : Fin b → ℚ, PrimalFeasible (Lax109476.RationalCertificates.toReal P) (realVector z) ∧
      bitSize (encodeVector z) ≤ 512*(bitSize (encodeProgram P)+1)^3 := by
  obtain ⟨c,hs,hv⟩ := Lax109476Proofs.CertificateSearch.solve_exists P
  have hb := Lax109476Proofs.SolverOutputBounds.solve_encoding_size P c hs
  have castFeasible (x : Fin b → ℚ) (hx : PrimalFeasible P x) :
      PrimalFeasible (Lax109476.RationalCertificates.toReal P) (realVector x) := by
    refine ⟨fun j => by change 0 ≤ (x j:ℝ); exact_mod_cast (hx.1 j), ?_⟩
    intro i
    change (∑ j, (P.A i j:ℝ)*(x j:ℝ)) ≤ (P.b i:ℝ)
    have h := hx.2 i
    unfold rowValue at h
    exact_mod_cast h
  cases c with
  | infeasible y => exact False.elim ((Lax109476Proofs.Certificates.certificate_soundness _ _ P _ hv) hf)
  | optimal x y =>
    refine ⟨x,castFeasible x hv.1,?_⟩
    simp only [encodeCertificate,Lax109476Proofs.EncodingSize.bitSize_append] at hb
    omega
  | unbounded x y =>
    refine ⟨x,castFeasible x hv.1,?_⟩
    simp only [encodeCertificate,Lax109476Proofs.EncodingSize.bitSize_append] at hb
    omega

end FairDivision.FE.MixedManna.Interval
