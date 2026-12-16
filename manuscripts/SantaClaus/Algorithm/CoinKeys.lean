import SantaClaus.Algorithm.ExchangeProgram

/-! All coordinates of the deeper-coin schedule in LP prefix order. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

abbrev CoinKey (s : ExchangeInput) := Layout.Node s × Agent s

def keyNumber (s : ExchangeInput) : CoinKey s ≃ Fin (Layout.count s.I.n s.h * s.I.n) :=
  (Equiv.prodCongr (Layout.numbering s s.h) (Equiv.refl _)).trans finProdFinEquiv

def coinKeys (s : ExchangeInput) : List (CoinKey s) := List.ofFn (keyNumber s).symm

theorem coinKeys_all (s : ExchangeInput) (w : CoinKey s) : w ∈ coinKeys s := by
  exact List.mem_ofFn.mpr ⟨keyNumber s w, (keyNumber s).symm_apply_apply w⟩

theorem coinKeys_bound (s : ExchangeInput) : (coinKeys s).length ≤ 2 * s.I.n^(s.h+1) := by
  rw [coinKeys, List.length_ofFn, pow_succ, ← mul_assoc]
  have h := Layout.count_bound s.I.n s.h s.hn
  exact Nat.mul_le_mul_right _ (by omega)

end SantaClaus
