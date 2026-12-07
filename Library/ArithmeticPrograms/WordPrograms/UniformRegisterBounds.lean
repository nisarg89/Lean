import ArithmeticPrograms.Rational.UniformFractionRegisters
import ArithmeticPrograms.CircuitCompiler.UniformBooleanCircuitTable

/-! Literal table-size and reference bounds for the protected source loops. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformFractionRegisters

open Complexity Std.Sat AIGRawBuilder RationalAIGMacros

variable {K U W : ℕ}

theorem fits_of_valid (aig : AIG (Fin K)) (rs : List (FractionRegister U))
    (hU : U ≤ W) (hCount : rs.length ≤ W) (hSize : 2 * aig.decls.size ≤ W)
    (hValid : ∀ r ∈ rs, ValidFraction aig r) : Fits W rs := by
  intro v hv
  simp only [fields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hv
  rcases hv with (rfl | rfl) | ⟨r, hr, hv⟩
  · exact hU
  · exact hCount
  · have h := hValid r hr
    simp only [rowFields, List.mem_cons, List.mem_append, UniformVectorTable.addresses,
      List.mem_ofFn] at hv
    rcases hv with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (UniformAIG.fanin_lt_twice_size aig r.negative h.1).le.trans hSize
    · exact (UniformAIG.fanin_lt_twice_size aig _ (h.2.1 i)).le.trans hSize
    · exact (UniformAIG.fanin_lt_twice_size aig _ (h.2.2 i)).le.trans hSize

theorem encoded_length (W : ℕ) (rs : List (FractionRegister U)) :
    (encode W rs).length = 2 * W + 2 + W * (2 + (1 + 2 * U) * rs.length) := by
  simp [encode, UniformNatTable.encode, pair_length, UniformNatTable.field_length,
    List.length_flatMap, fields_length]
  ring

end FairDivision.Optimization.UniformFractionRegisters

namespace FairDivision.Optimization.UniformVectorTable

open Complexity Std.Sat AIGRawBuilder

variable {K U W : ℕ}

theorem addresses_fit (aig : AIG (Fin K)) (r : AIGRawBuilder.Word U)
    (hSize : 2 * aig.decls.size ≤ W) (hr : validWord aig r) :
    ∀ v ∈ addresses r, v ≤ W := by
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact (UniformAIG.fanin_lt_twice_size aig _ (hr i)).le.trans hSize

theorem encoded_length (W : ℕ) (xs : List ℕ) :
    (encode W xs).length = 2 * W + 2 + W * (1 + xs.length) := by
  simp [encode, UniformNatTable.encode, pair_length, UniformNatTable.field_length,
    List.length_flatMap]
  ring

end FairDivision.Optimization.UniformVectorTable

namespace FairDivision.Optimization.UniformBooleanCircuitTable

open Complexity FairDivision.FE

variable {n o g : ℕ}

theorem fits_of_dimensions (C : BoolCircuit n o g) (W : ℕ)
    (hn : n ≤ W) (ho : o ≤ W) (hg : g ≤ W) (hTags : 5 ≤ W) : Fits W C := by
  intro v hv
  simp only [values, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_ofFn, List.mem_flatten] at hv
  rcases hv with ((rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨r, ⟨i, rfl⟩, hv⟩
  · exact hn
  · exact hg
  · exact ho
  · exact (C.output i).isLt.le.trans hg
  · suffices hGate : ∀ (gate : BoolGate n g) (k : ℕ), k ∈ gateFields gate → k ≤ W by
      exact hGate (C.gate i) v hv
    intro gate k hk
    cases gate <;>
      simp only [gateFields, List.mem_cons, List.not_mem_nil, or_false] at hk
    all_goals rcases hk with rfl | rfl | rfl
    all_goals first
    | omega
    | exact (Bool.toNat_le _).trans (by omega)

theorem encoded_length (W : ℕ) (C : BoolCircuit n o g) :
    (encode W C).length = 2 * W + 2 + W * (3 + o + 3 * g) := by
  simp [encode, UniformNatTable.encode, pair_length, UniformNatTable.field_length,
    List.length_flatMap, values_length]
  ring

end FairDivision.Optimization.UniformBooleanCircuitTable
