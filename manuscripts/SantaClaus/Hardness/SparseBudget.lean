import Mathlib.Data.Nat.Log

/-! A dyadic choice of the width-three sparsification parameter. -/
namespace SantaClaus.Sparse

def budget (q v : ℕ) := 2 ^ (Nat.log 2 (v+1) / q)

end SantaClaus.Sparse
