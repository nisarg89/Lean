import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBitsBridge
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Lax109476Proofs.RamBitLength

/-!
# Arithmetic invariant for a costed FE binary header writer

The public dimension field writes low-order binary digits. Repeated
halving exposes exactly one leading bit of `Nat.bits` per step. These facts
supply the ghost-list invariant for the fixed IMP+ output loop.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every positive natural's bit list starts with the bit that the RAM
obtains from its remainder modulo two. -/
theorem bits_cons_of_pos (v : ℕ) (hv : 0 < v) :
    v.bits = v.bodd :: (v / 2).bits := by
  cases hbits : v.bits with
  | nil =>
      have hsize : v.size = 0 := by
        have h := Nat.size_eq_bits_len v
        simpa [hbits] using h.symm
      have hpos : 0 < v.size := Nat.size_pos.mpr hv
      omega
  | cons b rest =>
      have hbodd : v.bodd = b := by
        simpa [hbits] using Nat.bodd_eq_bits_head v
      have hrest : (v / 2).bits = rest := by
        simpa [Nat.div2_val, hbits] using
          Nat.div2_bits_eq_tail v
      rw [hbodd, hrest]

/-- Subtracting twice the half leaves precisely the Boolean low bit,
represented as a natural word. -/
theorem lowBitWord_eq_remainder (v : ℕ) :
    v - 2 * (v / 2) =
      LiteralBitEmitterRAM.bitWord v.bodd := by
  have hdiv := Nat.mod_add_div v 2
  have hmod := Nat.mod_two_of_bodd v
  cases hb : v.bodd <;>
    simp [LiteralBitEmitterRAM.bitWord, hb] at hmod ⊢ <;>
    omega

/-- The output-loop invariant after one positive halving step: the
written prefix grows by precisely the next binary digit. -/
theorem binaryPrefix_step
    (n v : ℕ) (hv : 0 < v)
    («prefix» : List Bool)
    (hfull : n.bits = «prefix» ++ v.bits) :
    n.bits = («prefix» ++ [v.bodd]) ++ (v / 2).bits ∧
      LiteralBitEmitterRAM.bitWords («prefix» ++ [v.bodd]) =
        LiteralBitEmitterRAM.bitWords «prefix» ++
          [v - 2 * (v / 2)] := by
  constructor
  · rw [hfull, bits_cons_of_pos v hv]
    simp [List.append_assoc]
  · rw [lowBitWord_eq_remainder]
    simp [LiteralBitEmitterRAM.bitWords,
      List.map_append, List.append_assoc]

/-- The binary loop uses one iteration per bit of the input dimension. -/
theorem binaryLoop_step_decreases (v : ℕ) (hv : 0 < v) :
    (v / 2).size + 1 = v.size :=
  Lax109476Proofs.RamBitLength.size_half_succ v hv

end FairDivision.FE.Hardness
