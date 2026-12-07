import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadWXiRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadPricePositiveRAM
import ArithmeticPrograms.LinearProgramming.LaxReadTwoVectorsRawTotal

/-!
# Total FE vector-pair blocks on arbitrary rational payloads

Weights/potentials and prices/positive parts are each two fixed-length
vector scans. An earlier failure flag remains zero through both scans, and
the dimension registers survive.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawVectorBlocksTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamReadArray
open FairDivision.Optimization.LaxReadTwoVectorsRawTotal

private def vectorCost (M n : ℕ) : ℕ :=
  (36 * M.size + 115) * n + 26

private def afterWXi (xs : List ℕ) (n : ℕ) :=
  (xs.drop (3 * n)).drop (3 * n)
private def flagWXi (xs : List ℕ) (v n : ℕ) :=
  flag (xs.drop (3 * n)) (flag xs v n) n

private def afterPricePositive (xs : List ℕ) (m n : ℕ) :=
  (xs.drop (3 * m)).drop (3 * n)
private def flagPricePositive (xs : List ℕ) (v m n : ℕ) :=
  flag (xs.drop (3 * m)) (flag xs v m) n

theorem readWXi_raw_total_spec
    (B M n m v : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.w.s").length = n ∧
        (σ.arrs "fe.w.n").length = n ∧
        (σ.arrs "fe.w.d").length = n ∧
        (σ.arrs "fe.xi.s").length = n ∧
        (σ.arrs "fe.xi.n").length = n ∧
        (σ.arrs "fe.xi.d").length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadWXiRAM.readWXi
      (fun _ τ =>
        τ.inp = afterWXi xs n ∧
        τ.vars "input.remaining" = (afterWXi xs n).length ∧
        τ.vars "input.valid" = flagWXi xs v n ∧
        τ.InpBounded B ∧ τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = m)
      (2 * vectorCost M n) := by
  rintro σ ⟨hws, hwn, hwd, hxis, hxin, hxid,
    hin, hrem, hvalid, hbound, hfeN, hfeM⟩
  obtain ⟨τ, hr, hinτ, hremτ, hflagτ,
      hboundτ, hfeNτ, _⟩ :=
    (readTwoVectors_raw_total_spec
      B M n n v xs "fe.w" "fe.n" "fe.xi" "fe.n"
      h2 hMB hM hnB hnB hxB hv hwords
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide))
      σ ⟨hws, hwn, hwd, hxis, hxin, hxid,
        hin, hrem, hvalid, hbound, hfeN, hfeN⟩
  change Run B SpernerQPPaddedKKTReadWXiRAM.readWXi σ τ
    (((36 * M.size + 115) * n + 26) +
      ((36 * M.size + 115) * n + 26)) at hr
  change τ.inp = afterWXi xs n at hinτ
  change τ.vars "input.remaining" = (afterWXi xs n).length at hremτ
  change τ.vars "input.valid" = flagWXi xs v n at hflagτ
  refine ⟨τ, hr.mono (K' := 2 * vectorCost M n)
      (by dsimp only [vectorCost]; omega),
    hinτ, hremτ, hflagτ, hboundτ, hfeNτ, ?_⟩
  exact (hr.frame_var "fe.m" (by decide)).trans hfeM

theorem readPricePositive_raw_total_spec
    (B M n m v : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B)
    (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ =>
        (σ.arrs "fe.price.s").length = m ∧
        (σ.arrs "fe.price.n").length = m ∧
        (σ.arrs "fe.price.d").length = m ∧
        (σ.arrs "fe.positiveXi.s").length = n ∧
        (σ.arrs "fe.positiveXi.n").length = n ∧
        (σ.arrs "fe.positiveXi.d").length = n ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTReadPricePositiveRAM.readPricePositive
      (fun _ τ =>
        τ.inp = afterPricePositive xs m n ∧
        τ.vars "input.remaining" =
          (afterPricePositive xs m n).length ∧
        τ.vars "input.valid" = flagPricePositive xs v m n ∧
        τ.InpBounded B ∧ τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = m)
      (vectorCost M m + vectorCost M n) := by
  rintro σ ⟨hps, hpn, hpd, hus, hun, hud,
    hin, hrem, hvalid, hbound, hfeN, hfeM⟩
  obtain ⟨τ, hr, hinτ, hremτ, hflagτ,
      hboundτ, hfeMτ, hfeNτ⟩ :=
    (readTwoVectors_raw_total_spec
      B M m n v xs "fe.price" "fe.m"
      "fe.positiveXi" "fe.n"
      h2 hMB hM hmB hnB hxB hv hwords
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide))
      σ ⟨hps, hpn, hpd, hus, hun, hud,
        hin, hrem, hvalid, hbound, hfeM, hfeN⟩
  change Run B SpernerQPPaddedKKTReadPricePositiveRAM.readPricePositive σ τ
    (((36 * M.size + 115) * m + 26) +
      ((36 * M.size + 115) * n + 26)) at hr
  change τ.inp = afterPricePositive xs m n at hinτ
  change τ.vars "input.remaining" = (afterPricePositive xs m n).length at hremτ
  change τ.vars "input.valid" = flagPricePositive xs v m n at hflagτ
  exact ⟨τ, by simpa only [vectorCost] using hr,
    hinτ, hremτ, hflagτ, hboundτ, hfeNτ, hfeMτ⟩

end FairDivision.FE.SpernerQPPaddedKKTRawVectorBlocksTotalRAM
