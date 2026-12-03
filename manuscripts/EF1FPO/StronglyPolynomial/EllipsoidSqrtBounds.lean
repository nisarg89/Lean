import EF1FPO.StronglyPolynomial.EllipsoidSqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Size

open scoped Matrix
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5RamSize EF1FPO.V5EllipsoidRAM

namespace EF1FPO.V5EllipsoidSqrtBounds

def stateWidth (D k : ℕ) : ℕ := 60+6*k+14*D

def budgetExponent (D L : ℕ) : ℕ :=
  let h := 3*D+1
  5+D+h*h+h*(h+2*L+1)+L

def stepLimit (D M : ℕ) : ℕ := 4*(D+1)*(budgetExponent D (M+1)*D+1)

def gridExponent (D k : ℕ) : ℕ := 2*k+3*D+9

def formHeight (D M : ℕ) : ℕ :=
  D*(D*(stateWidth D (stepLimit D M)+M+1)+M+1)

def rootExponent (D M : ℕ) : ℕ := formHeight D M+2*gridExponent D (stepLimit D M)+1

def scalarBudget (D M : ℕ) : ℕ := max (3+2*(stateWidth D (stepLimit D M)+M))
  (V5EllipsoidSqrt.width (rootExponent D M) (gridExponent D (stepLimit D M)) (formHeight D M))

def setup : Block := .seq (.op (.addrCopy 17 18)) (pow2 30 20 19)

theorem of_size {q : ℚ} {L : ℕ}
    (h : q.num.natAbs.size + q.den.size ≤ L) : Height L q :=
  ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem signed_sum_height {ι : Type*} (s : Finset ι) (v : ι → ℚ) (L : ℕ)
    (h : ∀ i ∈ s, Height L (v i)) : Height (s.card*(L+1)) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Height]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul]
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    apply (h₁.add h₂).mono
    omega

private theorem cast_height {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) : Height M (z : ℚ) := by
  exact ⟨by simpa using hz.trans Nat.lt_two_pow_self.le,
    by simpa using Nat.one_le_pow M 2 (by decide)⟩

private theorem upper_of_height {q : ℚ} {L : ℕ} (h : Height L q) : q ≤ (2 : ℚ)^L := by
  have hden : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hden' : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hnum : (q.num : ℚ) ≤ (2 : ℚ)^L := by
    have habs : (q.num.natAbs : ℚ) ≤ (2 : ℚ)^L := by exact_mod_cast h.1
    rw [Nat.cast_natAbs, Int.cast_abs] at habs
    exact (le_abs_self _).trans habs
  rw [← q.num_div_den, div_le_iff₀ hden]
  exact hnum.trans (le_mul_of_one_le_right (by positivity) hden')

theorem step_envelope {D M k : ℕ} (A : Matrix (Fin D) (Fin D) ℚ) (c : Fin D → ℚ)
    (a : Fin D → ℤ) (hk : k ≤ stepLimit D M) (ha : ∀ i, (a i).natAbs ≤ M)
    (hA : ∀ i j, (A i j).num.natAbs.size + (A i j).den.size ≤ stateWidth D k)
    (hc : ∀ i, (c i).num.natAbs.size + (c i).den.size ≤ stateWidth D k) :
    let v : Fin D → ℚ := fun i => a i
    let q := v ⬝ᵥ (A *ᵥ v)
    Height (formHeight D M) q ∧
    q * ((2 : ℚ)^gridExponent D k)^2 ≤ ((2 : ℚ)^rootExponent D M)^2 - 1 ∧
    (∀ i j, ratBits (A i j) ≤ scalarBudget D M) ∧
    (∀ i, ratBits (c i) ≤ scalarBudget D M) ∧
    (∀ i, ratBits (v i) ≤ scalarBudget D M) ∧
    V5EllipsoidSqrt.width (rootExponent D M) (gridExponent D k) (formHeight D M) ≤ scalarBudget D M := by
  let S := stateWidth D (stepLimit D M)
  let v : Fin D → ℚ := fun i => a i
  let q := v ⬝ᵥ (A *ᵥ v)
  let U := D*(S+M+1)
  let H := formHeight D M
  let e := gridExponent D k
  let E := gridExponent D (stepLimit D M)
  let b := rootExponent D M
  have hS : stateWidth D k ≤ S := by dsimp [S,stateWidth]; omega
  have he : e ≤ E := by dsimp [e,E,gridExponent]; omega
  have vh (i : Fin D) : Height M (v i) := cast_height (ha i)
  have ah (i j : Fin D) : Height S (A i j) := (of_size (hA i j)).mono hS
  have ch (i : Fin D) : Height S (c i) := (of_size (hc i)).mono hS
  have uh (i : Fin D) : Height U ((A *ᵥ v) i) := by
    change Height U (∑ j, A i j * v j)
    simpa only [U,Finset.card_univ,Fintype.card_fin] using
      (signed_sum_height Finset.univ (fun j => A i j * v j) (S+M) (fun j _ => (ah i j).mul (vh j)))
  have hq : Height H q := by
    change Height H (∑ i, v i * (A *ᵥ v) i)
    have h := signed_sum_height Finset.univ (fun i => v i * (A *ᵥ v) i) (U+M)
      (fun i _ => by rw [Nat.add_comm]; exact (vh i).mul (uh i))
    simpa only [H,formHeight,U,S,Finset.card_univ,Fintype.card_fin] using h
  have hu : q * ((2 : ℚ)^e)^2 ≤ (2 : ℚ)^(H+2*E) := by
    calc
      _ ≤ (2 : ℚ)^H * ((2 : ℚ)^e)^2 := mul_le_mul_of_nonneg_right (upper_of_height hq) (sq_nonneg _)
      _ = (2 : ℚ)^(H+2*e) := by rw [pow_add, mul_comm 2 e, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : b = H+2*E+1 := rfl
  have hh : (1 : ℚ) ≤ (2 : ℚ)^(H+2*E) := one_le_pow₀ (by norm_num)
  have hguard : q*((2 : ℚ)^e)^2 ≤ ((2 : ℚ)^b)^2-1 := by
    apply hu.trans
    rw [hb, pow_succ (2 : ℚ) (H+2*E)]
    nlinarith [sq_nonneg ((2 : ℚ)^(H+2*E) - 1)]
  have hbits : 3+2*(S+M) ≤ scalarBudget D M := le_max_left ..
  have ewidth : V5EllipsoidSqrt.width b e H ≤ V5EllipsoidSqrt.width b E H := by
    unfold V5EllipsoidSqrt.width
    exact max_le_max (by omega) (max_le_max le_rfl (by omega))
  refine ⟨hq,hguard,fun i j => ?_,fun i => ?_,fun i => ?_,ewidth.trans (le_max_right ..)⟩
  · exact (ah i j).ratBits.trans (by omega)
  · exact (ch i).ratBits.trans (by omega)
  · exact (vh i).ratBits.trans (by omega)

open Block.Eval
theorem setup_correct (D M k W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hw : scalarBudget D M ≤ W) (hk : k ≤ stepLimit D M)
    (hb : m.index 18 = rootExponent D M) (he : m.index 19 = gridExponent D k) :
    ∃ t, (Fragment.ofBlock setup).Run (fun q : ℚ => ratBits q ≤ W) m (4*gridExponent D k+4) t ∧
      t.index 17 = rootExponent D M ∧ t.data 30 = (2 : ℚ)^gridExponent D k ∧
      (∀ i, i ≠ 30 → t.data i = m.data i) ∧
      (∀ i, i ≠ 17 → i ≠ 20 → t.index i = m.index i) := by
  let s := m.putIndex 17 (m.index 18)
  have hs : Safe W s := hm
  have he' : s.index 19 = gridExponent D k := by simp [s,he]
  have ge : gridExponent D k ≤ gridExponent D (stepLimit D M) := by unfold gridExponent; omega
  have hwidth : 3 + 2*(rootExponent D M + gridExponent D (stepLimit D M)) ≤ W :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hw))
  have hcopy := op_addrCopy m 17 18 hm hs
  obtain ⟨t,hr,ht,hdf,hif⟩ := pow2_correct 30 20 19 (gridExponent D k) W s hs (by decide) he' (by omega)
  have run : (Fragment.ofBlock setup).Run (fun q : ℚ => ratBits q ≤ W) m (1+(4*gridExponent D k+3)) t :=
    Fragment.Run.ofBlock (hcopy.seq hr)
  refine ⟨t,run.mono (by omega), ?_, ht, hdf, ?_⟩
  · rw [hif 17 (by decide)]; simp [s,hb]
  · intro i h₁ h₂
    rw [hif i h₂]
    exact Memory.putIndex_ne _ h₁ _

theorem setup_fixedAccess : Fragment.FixedAccess (Fragment.ofBlock setup) := inferInstance

end EF1FPO.V5EllipsoidSqrtBounds
