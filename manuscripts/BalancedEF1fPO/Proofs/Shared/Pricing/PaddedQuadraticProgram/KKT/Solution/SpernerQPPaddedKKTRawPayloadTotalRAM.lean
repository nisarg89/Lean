import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawValuationsTotalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawScalarsTotalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawVectorBlocksTotalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import Lax109476Proofs.RamEllipsoidStep

/-!
# Total FE query payload scan on arbitrary raw words

The four fixed reader blocks are composed without a successful-decoding
premise. The postcondition records only the physical suffix, the monotone
validity flag, and retained dimensions. The successful-parse theorem can be
used separately to recover all exact rational arrays when the flag is one.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawPayloadTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RamReadArray
open FairDivision.FE

def afterV (xs : List ℕ) (n m : ℕ) : List ℕ :=
  xs.drop (3 * (n * m))
def afterScalars (xs : List ℕ) (n m : ℕ) : List ℕ :=
  (((afterV xs n m).drop 3).drop 3).drop 3
def afterWXi (xs : List ℕ) (n m : ℕ) : List ℕ :=
  ((afterScalars xs n m).drop (3 * n)).drop (3 * n)
def afterAll (xs : List ℕ) (n m : ℕ) : List ℕ :=
  ((afterWXi xs n m).drop (3 * m)).drop (3 * n)

def flagV (xs : List ℕ) (n m v : ℕ) : ℕ :=
  flag xs v (n * m)
def flagScalars (xs : List ℕ) (n m v : ℕ) : ℕ :=
  let r := afterV xs n m
  let a := flag r (flagV xs n m v) 1
  let b := flag (r.drop 3) a 1
  flag ((r.drop 3).drop 3) b 1
def flagWXi (xs : List ℕ) (n m v : ℕ) : ℕ :=
  let r := afterScalars xs n m
  flag (r.drop (3 * n)) (flag r (flagScalars xs n m v) n) n
def flagAll (xs : List ℕ) (n m v : ℕ) : ℕ :=
  let r := afterWXi xs n m
  flag (r.drop (3 * m)) (flag r (flagWXi xs n m v) m) n

/-- Parsing failure is monotone across all eight rational fields. -/
theorem flagAll_le_one (xs : List ℕ) (n m v : ℕ)
    (hv : v ≤ 1) : flagAll xs n m v ≤ 1 := by
  unfold flagAll flagWXi flagScalars flagV
  dsimp
  repeat' apply flag_le_one
  exact hv

/-- All eight rational query arrays have their physical reader lengths. -/
def RawExtents (n m : ℕ) (σ : Env) : Prop :=
  Extents "fe.v" (n * m) σ ∧
  Extents "fe.rho" 1 σ ∧
  Extents "fe.M0" 1 σ ∧
  Extents "fe.lam" 1 σ ∧
  Extents "fe.w" n σ ∧
  Extents "fe.xi" n σ ∧
  Extents "fe.price" m σ ∧
  Extents "fe.positiveXi" n σ

theorem query_inputExtents_iff_rawExtents
    (q : SpernerQPPaddedKKTQuery) (σ : Env) :
    q.InputExtents σ ↔ RawExtents q.n q.m σ := by
  rfl

private theorem suffix_bound (xs : List ℕ) (k B M : ℕ)
    (hlen : xs.length < B)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    (xs.drop k).length < B ∧
      ∀ z ∈ xs.drop k, z ≤ M := by
  constructor
  · simp only [List.length_drop]
    omega
  · intro z hz
    exact hwords z (List.mem_of_mem_drop hz)

private def cost (M n m : ℕ) : ℕ :=
  ((36 * M.size + 115) * (n * m) + 28) +
    3 * ((36 * M.size + 115) + 28) +
    2 * ((36 * M.size + 115) * n + 26) +
    ((36 * M.size + 115) * m + 26) +
    ((36 * M.size + 115) * n + 26)

theorem readPayload_raw_total_spec
    (B M n m v : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hnB : n < B) (hmB : m < B) (hnmB : n * m < B)
    (hxB : xs.length < B) (hv : v ≤ 1)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => RawExtents n m σ ∧
        σ.inp = xs ∧ σ.vars "input.remaining" = xs.length ∧
        σ.vars "input.valid" = v ∧ σ.InpBounded B ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      SpernerQPPaddedKKTQueryReaderRAM.readPayload
      (fun _ τ => τ.inp = afterAll xs n m ∧
        τ.vars "input.remaining" = (afterAll xs n m).length ∧
        τ.vars "input.valid" = flagAll xs n m v ∧
        τ.InpBounded B ∧ τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = m)
      (cost M n m) := by
  rintro σ ⟨⟨hvExt, hρExt, hM₀Ext, hlamExt,
    hwExt, hxiExt, hpExt, huExt⟩,
    hin, hrem, hvalid, hbound, hfeN, hfeM⟩
  obtain ⟨τ₁, hr₁, _, hin₁, hrem₁,
      hflag₁, hbound₁, _, hn₁, hm₁⟩ :=
    (SpernerQPPaddedKKTRawValuationsTotalRAM.readValuations_raw_total_spec
      B M n m v xs h2 hMB hM hnB hmB hnmB hxB hv hwords)
      σ ⟨hvExt ".s" (by simp), hvExt ".n" (by simp),
        hvExt ".d" (by simp), hin, hrem, hvalid,
        hbound, hfeN, hfeM⟩
  have hρ₁ : Extents "fe.rho" 1 τ₁ :=
    extents_frame hr₁ _ _ hρExt (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hM₀₁ : Extents "fe.M0" 1 τ₁ :=
    extents_frame hr₁ _ _ hM₀Ext (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hlam₁ : Extents "fe.lam" 1 τ₁ :=
    extents_frame hr₁ _ _ hlamExt (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have ⟨hAfterVB, hAfterVWords⟩ :=
    suffix_bound xs (3 * (n * m)) B M hxB hwords
  have hflagVBound : flagV xs n m v ≤ 1 :=
    flag_le_one xs v (n * m) hv
  obtain ⟨τ₂, hr₂, hin₂, hrem₂,
      hflag₂, hbound₂, hn₂, hm₂⟩ :=
    (SpernerQPPaddedKKTRawScalarsTotalRAM.readScalars_raw_total_spec
      B M n m (flagV xs n m v) (afterV xs n m)
      h2 hMB hM hAfterVB hflagVBound hAfterVWords)
      τ₁ ⟨hρ₁ ".s" (by simp), hρ₁ ".n" (by simp),
        hρ₁ ".d" (by simp),
        hM₀₁ ".s" (by simp), hM₀₁ ".n" (by simp),
        hM₀₁ ".d" (by simp),
        hlam₁ ".s" (by simp), hlam₁ ".n" (by simp),
        hlam₁ ".d" (by simp),
        by simpa [afterV] using hin₁,
        by simpa [afterV] using hrem₁,
        by simpa [flagV] using hflag₁,
        hbound₁, hn₁, hm₁⟩
  change τ₂.inp = afterScalars xs n m at hin₂
  change τ₂.vars "input.remaining" = (afterScalars xs n m).length at hrem₂
  change τ₂.vars "input.valid" = flagScalars xs n m v at hflag₂
  have hw₂ : Extents "fe.w" n τ₂ :=
    extents_frame (hr₁.seq hr₂) _ _ hwExt (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hxi₂ : Extents "fe.xi" n τ₂ :=
    extents_frame (hr₁.seq hr₂) _ _ hxiExt (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have ⟨hAfterSB, hAfterSWords⟩ :=
    suffix_bound (afterV xs n m) 9 B M hAfterVB hAfterVWords
  have hflagSBound : flagScalars xs n m v ≤ 1 := by
    unfold flagScalars
    have h₁ := flag_le_one (afterV xs n m) (flagV xs n m v)
      1 hflagVBound
    have h₂ := flag_le_one ((afterV xs n m).drop 3) _ 1 h₁
    exact flag_le_one (((afterV xs n m).drop 3).drop 3) _ 1 h₂
  obtain ⟨τ₃, hr₃, hin₃, hrem₃,
      hflag₃, hbound₃, hn₃, hm₃⟩ :=
    (SpernerQPPaddedKKTRawVectorBlocksTotalRAM.readWXi_raw_total_spec
      B M n m (flagScalars xs n m v) (afterScalars xs n m)
      h2 hMB hM hnB
      (by simpa [afterScalars, List.drop_drop] using hAfterSB)
      hflagSBound
      (by
        intro z hz
        exact hAfterSWords z
          (by simpa [afterScalars, List.drop_drop] using hz)))
      τ₂ ⟨hw₂ ".s" (by simp), hw₂ ".n" (by simp),
        hw₂ ".d" (by simp),
        hxi₂ ".s" (by simp), hxi₂ ".n" (by simp),
        hxi₂ ".d" (by simp),
        hin₂, hrem₂, hflag₂,
        hbound₂, hn₂, hm₂⟩
  change τ₃.inp = afterWXi xs n m at hin₃
  change τ₃.vars "input.remaining" = (afterWXi xs n m).length at hrem₃
  change τ₃.vars "input.valid" = flagWXi xs n m v at hflag₃
  have hp₃ : Extents "fe.price" m τ₃ :=
    extents_frame (hr₁.seq (hr₂.seq hr₃)) _ _ hpExt (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hu₃ : Extents "fe.positiveXi" n τ₃ :=
    extents_frame (hr₁.seq (hr₂.seq hr₃)) _ _ huExt (by
      intro s hs
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> decide)
  have hAfterWB : (afterWXi xs n m).length < B := by
    have hS : (afterScalars xs n m).length < B := by
      simpa [afterScalars, List.drop_drop] using hAfterSB
    simp only [afterWXi, List.length_drop]
    omega
  have hAfterWWords : ∀ z ∈ afterWXi xs n m, z ≤ M := by
    intro z hz
    exact hwords z (by
      simp [afterWXi, afterScalars, afterV, List.drop_drop] at hz
      exact List.mem_of_mem_drop hz)
  have hflagWBound : flagWXi xs n m v ≤ 1 := by
    unfold flagWXi
    have h₁ := flag_le_one (afterScalars xs n m)
      (flagScalars xs n m v) n hflagSBound
    exact flag_le_one ((afterScalars xs n m).drop (3 * n)) _ n h₁
  obtain ⟨τ₄, hr₄, hin₄, hrem₄,
      hflag₄, hbound₄, hn₄, hm₄⟩ :=
    (SpernerQPPaddedKKTRawVectorBlocksTotalRAM.readPricePositive_raw_total_spec
      B M n m (flagWXi xs n m v) (afterWXi xs n m)
      h2 hMB hM hnB hmB hAfterWB hflagWBound hAfterWWords)
      τ₃ ⟨hp₃ ".s" (by simp), hp₃ ".n" (by simp),
        hp₃ ".d" (by simp),
        hu₃ ".s" (by simp), hu₃ ".n" (by simp),
        hu₃ ".d" (by simp),
        hin₃, hrem₃, hflag₃,
        hbound₃, hn₃, hm₃⟩
  change τ₄.inp = afterAll xs n m at hin₄
  change τ₄.vars "input.remaining" = (afterAll xs n m).length at hrem₄
  change τ₄.vars "input.valid" = flagAll xs n m v at hflag₄
  refine ⟨τ₄, ?_,
    hin₄, hrem₄, hflag₄,
    hbound₄, hn₄, hm₄⟩
  have hrun := hr₁.seq (hr₂.seq (hr₃.seq hr₄))
  change Run B SpernerQPPaddedKKTQueryReaderRAM.readPayload σ τ₄
    (((36 * M.size + 115) * (n * m) + 28) +
      (3 * ((36 * M.size + 115) + 28) +
        (2 * ((36 * M.size + 115) * n + 26) +
          (((36 * M.size + 115) * m + 26) +
            ((36 * M.size + 115) * n + 26))))) at hrun
  exact hrun.mono (K' := cost M n m) (by dsimp only [cost]; omega)

end FairDivision.FE.SpernerQPPaddedKKTRawPayloadTotalRAM
