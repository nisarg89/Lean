import EF1FPO.StronglyPolynomial.GridTrialPacket
import EF1FPO.StronglyPolynomial.CeilingSize
import EF1FPO.StronglyPolynomial.PoweredBidsRAM

/-! Bit bounds for the powered-grid leaf loader and the final powered bids.
Reuse the exact rational height calculus and product length bound. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridOperandWidth
open OAI.Optimization.LinearProgramming RAM
open V5RamSize (Height)
open NativePrimitiveNames (gridCount gridFactors)

def leafHeight (n L : ℕ) : ℕ := L*((6*n+1)*(n+1)+2)
def leafWidth (n L : ℕ) : ℕ := 3+2*leafHeight n L

structure Bounds (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (L : ℕ) : Prop where
  loader : V5GridLevelsRAM.Arithmetic (fun q => ratBits q≤leafWidth J.n L) b phi
  gains : V5GridGainsRAM.Arithmetic J (fun q => ratBits q≤leafWidth J.n L)
  levels : ∀ i a, Height (leafHeight J.n L) (V5Grid.level J.n (b i) phi a)
  factors : ∀ e : Fin (gridCount J), Height (leafHeight J.n L) (gridFactors J b phi e)

theorem bounds (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (L : ℕ)
    (value : ∀ i g, Height L (J.v i g)) (center : ∀ i, Height L (b i)) (floor : Height L phi) :
    Bounds J b phi L := by
  let n := J.n
  let H := leafHeight n L
  let U := L+L*(2*n)
  have one : Height 0 (1 : ℚ) := by norm_num [Height]
  have zero : Height 0 (0 : ℚ) := by norm_num [Height]
  have main : U*(n+1)+L*(2*V5Grid.radius n) ≤ H := by
    have eq : U*(n+1)+L*(2*V5Grid.radius n)+2*L=H := by
      unfold U H leafHeight V5Grid.radius V5Grid.exponent
      ring
    omega
  have lowBound : U≤H := by
    have p : U≤U*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have powerBound : U*(n+1)≤H := by omega
  have gainBound : (L+L)*(n+1)≤H := by
    have nn : 2*(n+1)≤(6*n+1)*(n+1)+2 := by
      cases n with
      | zero => decide
      | succ n =>
        have h := Nat.mul_le_mul_right (n+1+1) (show 2≤6*(n+1)+1 by omega)
        exact h.trans (Nat.le_add_right _ _)
    change (L+L)*(n+1) ≤ L*((6*n+1)*(n+1)+2)
    calc
      _ = L*(2*(n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ nn
  have low (i : J.Agent) : Height U (V5Grid.low n (b i) phi) :=
    (center i).div (floor.pow (2*n))
  have levels (i : J.Agent) (a : V5Grid.Index n) : Height H (V5Grid.level n (b i) phi a) := by
    have bound : a.val≤2*V5Grid.radius n := by
      have ha := a.isLt
      change a.val<2*V5Grid.radius n+1 at ha
      omega
    exact (((low i).pow (n+1)).mul (floor.pow_le bound)).mono main
  have ratio (i j : J.Agent) (g : J.Good) (a : ℕ) (ha : a≤n+1) :
      Height H ((J.v j g/J.v i g)^a) :=
    (((value j g).div (value i g)).pow_le ha).mono gainBound
  have leaves (p : V5Grid.Solver.Primitive J) : Height H (V5Grid.Solver.primitiveValue J b phi p) := by
    rcases p with ⟨i,a⟩|⟨i,j,g⟩
    · exact levels i a
    · change Height H (if 0 < V5Grid.gain J i j g then V5Grid.gain J i j g else 1)
      split
      · exact ratio i j g (n+1) le_rfl
      · exact one.mono (Nat.zero_le _)
  refine ⟨⟨(one.mono (Nat.zero_le H)).ratBits,?_,fun i => ((low i).mono lowBound).ratBits,
    fun i _ a => (((low i).pow_le a).mono powerBound).ratBits,
    fun i a => (levels i a).ratBits⟩,
    ⟨(zero.mono (Nat.zero_le H)).ratBits,(one.mono (Nat.zero_le H)).ratBits,
      fun i j g _ _ _ e h => (ratio i j g e h).ratBits⟩,levels,?_⟩
  · intro e he
    have h : L*(2*n)≤H := by dsimp [U] at lowBound; omega
    exact ((floor.pow_le he).mono h).ratBits
  · intro e
    rcases NativePrimitiveNames.gridCases J e with ⟨d,rfl⟩|⟨p,rfl⟩
    · rw [NativePrimitiveNames.gridFactors_dummy]
      exact one.mono (Nat.zero_le _)
    · rw [NativePrimitiveNames.gridFactors_index]
      exact leaves p

theorem powered_bids (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (L W : ℕ)
    (size : Bounds J b phi L) (value : ∀ i g, Height L (J.v i g)) (floor : Height L phi)
    (out : V5Exact.Output J.n (gridCount J))
    (correct : V5Exact.Correct (GridTrialPacket.gridSystem J b phi) (gridFactors J b phi) out)
    (wide : V5PoweredBidsRAM.bits J.n (leafHeight J.n L*(J.n+1)) ≤ W) :
    V5PoweredBidsRAM.Arithmetic (fun q => ratBits q≤W) J phi out.products := by
  let H := leafHeight J.n L
  let X := H*(J.n+1)
  have l : L≤X := by
    have h : L≤H := Nat.le_mul_of_pos_right _ (by positivity)
    exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have products (i : J.Agent) : Height X (out.products i) := by
    rw [correct.product_eq]
    have p := V5CeilingSize.list_product_height ((out.paths i).map (gridFactors J b phi))
      (L:=H) (fun q h => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp h; exact size.factors e)
    apply p.mono
    rw [List.length_map]
    exact Nat.mul_le_mul_left _ ((correct.pathLength i).trans (Nat.le_succ _))
  have arithmetic := V5PoweredBidsRAM.arithmetic_of_heights
    (fun i g => (value i g).mono l) products (floor.mono l)
  exact ⟨fun p k hk => (arithmetic.partials p k hk).trans wide,
    fun p => (arithmetic.scan p).trans wide⟩
end EF1FPO.StronglyPolynomial.GridOperandWidth
