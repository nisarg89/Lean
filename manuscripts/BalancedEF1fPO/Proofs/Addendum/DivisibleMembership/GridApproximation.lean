import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.GridWords
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.MeshBudget

/-! The first vertex of a fully labeled cell gives a sufficiently small branch residual. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace FairDivision.FE.MixedManna.DivisibleMembership

open Complexity FairDivision.Optimization BoundedLaxFieldsFP RationalWordOpsFP
open SquareUpdateWords CRNT.Analysis.SpernerN SpernerND

theorem first_vertex_has_small_residual {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) (top : SpernerColoring (stateDimension (n * m))
      (GridWords.meshSize (rationalInstanceBits v)))
    (c : Cell (stateDimension (n * m)) (GridWords.meshSize (rationalInstanceBits v)))
    (hcell : isPanchromatic top.color c.simplexVerts)
    (hlabel :
      let source := rationalInstanceBits v
      let v' (i g : Fin (n*m)) : ℝ := (cloneValues v i g : ℚ)
      let F := inducedSimplexMap (unitUpdate v' (Parameters.floor source.length (n * m))
        (Parameters.priceLimit source.length (n * m)))
      ∀ p, F (realGridPoint p) (top.color p) ≤ realGridPoint p (top.color p)) :
    let source := rationalInstanceBits v
    ∃ (a : PacketData (n*m)) (η : ℚ),
      GridWords.squarePacket (pair source (block (List.ofFn (c.vertex 0).1))) = a.word ∧
      a.v = cloneValues v ∧
      a.δ = Parameters.floor source.length (n*m) ∧
      a.P = Parameters.priceLimit source.length (n*m) ∧
      coordinatesInBox (a.δ : ℝ) (a.P : ℝ) a.toState ∧
      0 ≤ η ∧
      CoordinateClose (coordinateValue (update (fun i g => (a.v i g : ℝ)) (a.δ : ℝ) (a.P : ℝ) a.toState))
        (coordinateValue a.toState) η ∧
      η < 1 / (recoveryDenominator (BranchInstance.program a) : ℚ) ^ 2 := by
  dsimp only
  let source := rationalInstanceBits v
  let N := n*m
  let d := stateDimension N
  let q := GridWords.meshSize source
  let v' (i g : Fin N) : ℝ := (cloneValues v i g : ℚ)
  let δ := Parameters.floor source.length N
  let P := Parameters.priceLimit source.length N
  let C := Parameters.valuationBound source.length
  let F := inducedSimplexMap (unitUpdate v' (δ : ℝ) (P : ℝ))
  have hN : 0 < N := Nat.mul_pos hn hm
  have hq : 0 < q := Nat.pow_pos (by decide)
  have h0δ : 0 ≤ (δ : ℝ) := (Parameters.floor_bounds source.length N).1.le
  have h1δQ : δ ≤ (1 / 2 : ℚ) := by
    unfold δ Parameters.floor
    rw [pow_succ]
    have h := pow_le_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℚ) ≤ 1) (n := (2 * source.length + 1) * N)
    exact (mul_le_mul_of_nonneg_right h (by norm_num)).trans (by norm_num)
  have h1δ : (δ : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h1δQ
  have hC : 0 < C := Nat.pow_pos (by decide)
  have hP : (1 : ℝ) ≤ (P : ℝ) := by
    have hn : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos N)
    have hc : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hcast : (P : ℝ) = 8 * ((N + 1 : ℕ) : ℝ) * (C : ℝ) := by
      simp only [P, Parameters.priceLimit, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, C]
    rw [hcast]
    calc
      1 ≤ ((N + 1 : ℕ) : ℝ) * (C : ℝ) :=
        hn.trans (le_mul_of_one_le_right (by positivity) hc)
      _ ≤ 8 * ((N + 1 : ℕ) : ℝ) * (C : ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity)
  have hbounded : ∀ i g, |v' i g| ≤ (C : ℝ) :=
    (Parameters.clone_parameter_correct hn hm v).2.1
  let K := (d : ℝ) * (4 * (P : ℝ) * stateModulus N (C : ℝ))
  have hK : 0 ≤ K := by unfold K stateModulus; positivity
  have hF (x : Fin (d+1) → ℝ) (_ : InSimplex x) : InSimplex (F x) :=
    encodeBox_in_simplex _ (unitUpdate_in_box v' δ P (by linarith) (by linarith)
      (decodeBox x))
  have hLip (x y : Fin (d+1) → ℝ) (_ : InSimplex x) (_ : InSimplex y)
      (hh : ∀ i, |x i - y i| ≤ 1 / (q : ℝ)) : ∀ i, |F x i - F y i| ≤ K / (q : ℝ) := by
    have h := inducedMap_modulus hN v' δ P (C : ℝ) (1 / (q : ℝ))
      h0δ h1δ hP (Nat.cast_nonneg C) (by positivity) hbounded x y hh
    simpa only [CoordinateClose, F, K, d, mul_one_div] using h
  let x := realGridPoint (c.vertex 0)
  let ε : ℝ := ((d + 1 : ℕ) : ℝ) * ((1 + K) / (q : ℝ))
  have hres : CoordinateClose (F x) x ε := by
    intro i
    rw [abs_sub_comm]
    exact grid_residual_at_first_vertex hq F hF K hK hLip top c hcell hlabel i
  have hClose := state_residual_of_simplex_residual hN v' δ P ε
    h0δ h1δ hP (by unfold ε; positivity) x hres
  obtain ⟨a, ha, haδ, haP, hw, hs⟩ := GridWords.packet_exact hn hm v (c.vertex 0)
  let μ : ℚ := 3 + (C : ℚ) + (N : ℚ) + 4 * (N : ℚ)^2 * (C : ℚ)
  let η : ℚ := 2 * P * (d : ℚ) * ((d + 1 : ℕ) : ℚ) *
    (1 + (d : ℚ) * (4 * P * μ)) / (q : ℚ)
  have hcast : (η : ℝ) = 2 * (P : ℝ) * (d : ℝ) * ε := by
    simp only [η, ε, μ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_pow, K, stateModulus]
    ring
  have hb : coordinatesInBox (a.δ : ℝ) (a.P : ℝ) a.toState := by
    rw [hs, haδ, haP]
    intro j
    have hx := decodeBox_in_box x (stateCode N j)
    let low := coordinateLow (δ : ℝ) (P : ℝ) j
    let high := coordinateHigh (P : ℝ) j
    have hw : 0 ≤ high - low := by
      rcases j with ⟨i,g⟩ | (i | (g | i)) <;>
        simp only [low, high, coordinateLow, coordinateHigh] <;> linarith
    have hval : coordinateValue (unitToState (δ : ℝ) (P : ℝ) (decodeBox x)) j =
        low + (high - low) * decodeBox x (stateCode N j) := by
      rcases j with ⟨i,g⟩ | (i | (g | i)) <;> rfl
    rw [hval]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hw hx.1),
      by linarith only [mul_le_mul_of_nonneg_left hx.2 hw]⟩
  refine ⟨a, η, hw, ha, haδ, haP, hb, ?_, ?_, ?_⟩
  · exact Rat.cast_nonneg.mp (by rw [hcast]; unfold ε; positivity)
  · rw [hs, haδ, haP, ha, hcast]
    exact hClose
  · have hp := MeshBudget.precision hn hm v a ha haδ haP
    apply (Rat.cast_lt (K := ℝ)).mp
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
    rw [hcast]
    change 2 * (P : ℝ) * (d : ℝ) * ε < _
    rw [haP] at hp
    convert hp using 1
    unfold ε K q GridWords.meshSize GridWords.meshExponent d N C P source
    push_cast
    ring

end FairDivision.FE.MixedManna.DivisibleMembership
