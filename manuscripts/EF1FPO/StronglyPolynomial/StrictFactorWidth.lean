import EF1FPO.StronglyPolynomial.FactorLoader

/-! An ambient scalar width for strict primitive-factor loading. -/
set_option autoImplicit false
namespace EF1FPO.StrictFactorWidth
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5RamSize (Height)

def heightBound (n L : ℕ) : ℕ := (2*L+1)*(2*n)+4*L+2

theorem arithmetic (J : Instance) (d : V5DecisionAlgorithm.Input J) (pos : ∀ i, 0 < d.rho i)
    (L W : ℕ) (raw : ∀ i g, ratBits (J.v i g) ≤ L)
    (ratios : ∀ i, ratBits (d.rho i) ≤ L) (phi : ratBits d.phi ≤ L)
    (wide : 3+2*heightBound J.n L ≤ W) :
    (∀ (i : J.Agent) (g : J.Good), ratBits (d.rho i*J.v i g) ≤ W) ∧
    StrictFloor.Arithmetic (fun q => ratBits q ≤ W) J.n d.phi ∧
    V5GridGainsRAM.ArithmeticAt (StrictGains.scaled J d pos) 0 (fun q => ratBits q ≤ W) := by
  have data (i : J.Agent) (g : J.Good) : Height (2*L) (d.rho i*J.v i g) := by
    simpa only [two_mul] using (V5RamSize.height_of_ratBits (ratios i)).mul
      (V5RamSize.height_of_ratBits (raw i g))
  have cover {q : ℚ} {H : ℕ} (h : Height H q) (size : H ≤ heightBound J.n L) : ratBits q ≤ W :=
    (h.mono size).ratBits.trans wide
  have bound : (2*L+1)*(2*J.n) ≤ heightBound J.n L := by unfold heightBound; omega
  have four : 4*L ≤ heightBound J.n L := by unfold heightBound; omega
  have small : 2*L ≤ heightBound J.n L := by omega
  have unit : ratBits (1:ℚ) ≤ W := cover (show Height 0 (1:ℚ) by unfold Height; decide) (Nat.zero_le _)
  have two : ratBits (2:ℚ) ≤ W :=
    cover (show Height 1 (2:ℚ) by unfold Height; decide) (by unfold heightBound; omega)
  have square : Height (2*L) (d.phi^2) := by
    simpa only [Nat.mul_comm] using (V5RamSize.height_of_ratBits phi).pow 2
  have basis : Height (2*L+1) (V5DecisionSetupRAM.basis d.phi) := by
    unfold V5DecisionSetupRAM.basis
    by_cases h : d.phi^2 ≤ (2:ℚ)
    · rw [max_eq_left h]
      exact (show Height 1 (2:ℚ) by unfold Height; decide).mono (by omega)
    · rw [max_eq_right (le_of_not_ge h)]
      exact square.mono (Nat.le_succ _)
  refine ⟨fun i g => cover (data i g) small,
    ⟨unit,two,cover square small,fun j hj => cover (basis.pow_le hj) bound,?_⟩,?_⟩
  · unfold V5DecisionSetupRAM.floorValue
    exact cover (basis.pow (2*J.n)).inv bound
  · refine ⟨cover (show Height 0 (0:ℚ) by unfold Height; decide) (Nat.zero_le _),unit,?_⟩
    intro i j g _ _ _ e he
    have h := (data j g).div (data i g)
    have hh : Height (4*L) (d.rho j*J.v j g/(d.rho i*J.v i g)) := by
      simpa only [show 2*L+2*L=4*L by omega] using h
    exact cover (hh.pow_le he) (by simpa only [Nat.zero_add,Nat.mul_one] using four)

end EF1FPO.StrictFactorWidth
