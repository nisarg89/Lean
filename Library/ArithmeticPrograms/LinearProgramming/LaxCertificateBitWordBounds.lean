import Lax759944Proofs.Encoding

/-!
# Word bounds from a binary certificate-size cap

The imported encoding library already bounds every word and the list length
by a power of two of the full binary size. This small adapter packages the
form needed to choose a uniform RAM word modulus for the exact LP output
reader.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax759944.BinaryWordEncoding

theorem words_le_two_pow_of_bitSize_le
    (xs : List ℕ) (C : ℕ) (hC : bitSize xs ≤ C) :
    ∀ u ∈ xs, u ≤ 2 ^ (C + 1) := by
  intro u hu
  have hword := Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu
  have hpow : 2 ^ (bitSize xs + 1) ≤ 2 ^ (C + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact (hword.trans_le hpow).le

theorem length_lt_two_pow_of_bitSize_le
    (xs : List ℕ) (C : ℕ) (hC : bitSize xs ≤ C) :
    xs.length < 2 ^ (C + 1) := by
  have hlength := Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one xs
  exact hlength.trans_le (Nat.pow_le_pow_right (by omega) (by omega))

end FairDivision.Optimization
