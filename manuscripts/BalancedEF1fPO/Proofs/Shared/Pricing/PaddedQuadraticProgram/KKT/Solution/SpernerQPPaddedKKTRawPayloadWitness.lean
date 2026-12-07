import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryPrefix
import ArithmeticPrograms.LinearProgramming.LaxRawRowsFlat

/-!
# Exact parse witness for an arbitrary FE rational payload prefix

A successful pure prefix parse supplies these intermediate raw word suffixes.
Naming them once makes the costed reader composition independent of how each
rational was spelled.  The final suffix is the LP solver reply in the framed
parser and is empty in the ordinary FE preprocessor.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.WordDecoding

structure SpernerQPPaddedKKTRawPayloadWitness
    (q : SpernerQPPaddedKKTQuery)
    (xs reply : List ℕ) where
  afterV : List ℕ
  afterRho : List ℕ
  afterM0 : List ℕ
  afterLam : List ℕ
  afterW : List ℕ
  afterXi : List ℕ
  afterPrice : List ℕ
  hV : readRows q.m q.n xs = some (q.v, afterV)
  hRho : readRational afterV = some (q.rho, afterRho)
  hM0 : readRational afterRho = some (q.M₀, afterM0)
  hLam : readRational afterM0 = some (q.lam, afterLam)
  hW : readVector q.n afterLam = some (q.w, afterW)
  hXi : readVector q.n afterW = some (q.x.xi, afterXi)
  hPrice : readVector q.m afterXi = some (q.x.price, afterPrice)
  hPositive : readVector q.n afterPrice =
    some (q.x.positiveXi, reply)

/-- Every intermediate suffix comes from dropping an exact number of words. -/
theorem SpernerQPPaddedKKTRawPayloadWitness.drop_formulas
    {q : SpernerQPPaddedKKTQuery}
    {xs reply : List ℕ}
    (h : SpernerQPPaddedKKTRawPayloadWitness q xs reply) :
    h.afterV = xs.drop (3 * (q.n * q.m)) ∧
    h.afterRho = h.afterV.drop 3 ∧
    h.afterM0 = h.afterRho.drop 3 ∧
    h.afterLam = h.afterM0.drop 3 ∧
    h.afterW = h.afterLam.drop (3 * q.n) ∧
    h.afterXi = h.afterW.drop (3 * q.n) ∧
    h.afterPrice = h.afterXi.drop (3 * q.m) ∧
    reply = h.afterPrice.drop (3 * q.n) := by
  have hflat := FairDivision.Optimization.readRows_as_flatVector
    q.m q.n xs h.afterV q.v h.hV
  refine ⟨(Lax109476Proofs.RamReadArray.readVector_correct
      (q.n * q.m) xs
      (fun k : Fin (q.n * q.m) => q.v k.divNat k.modNat)
      h.afterV hflat).2.2.symm,
    (Lax109476Proofs.RamReadArray.rational_drop
      h.afterV q.rho h.afterRho h.hRho).symm,
    (Lax109476Proofs.RamReadArray.rational_drop
      h.afterRho q.M₀ h.afterM0 h.hM0).symm,
    (Lax109476Proofs.RamReadArray.rational_drop
      h.afterM0 q.lam h.afterLam h.hLam).symm,
    (Lax109476Proofs.RamReadArray.readVector_correct
      q.n h.afterLam q.w h.afterW h.hW).2.2.symm,
    (Lax109476Proofs.RamReadArray.readVector_correct
      q.n h.afterW q.x.xi h.afterXi h.hXi).2.2.symm,
    (Lax109476Proofs.RamReadArray.readVector_correct
      q.m h.afterXi q.x.price h.afterPrice h.hPrice).2.2.symm,
    (Lax109476Proofs.RamReadArray.readVector_correct
      q.n h.afterPrice q.x.positiveXi reply h.hPositive).2.2.symm⟩

/-- A common raw-word bound passes to each decoder suffix. -/
theorem SpernerQPPaddedKKTRawPayloadWitness.word_bounds
    {q : SpernerQPPaddedKKTQuery}
    {xs reply : List ℕ}
    (h : SpernerQPPaddedKKTRawPayloadWitness q xs reply)
    (M : ℕ) (hwords : ∀ z ∈ xs, z ≤ M) :
    (∀ z ∈ h.afterV, z ≤ M) ∧
    (∀ z ∈ h.afterRho, z ≤ M) ∧
    (∀ z ∈ h.afterM0, z ≤ M) ∧
    (∀ z ∈ h.afterLam, z ≤ M) ∧
    (∀ z ∈ h.afterW, z ≤ M) ∧
    (∀ z ∈ h.afterXi, z ≤ M) ∧
    (∀ z ∈ h.afterPrice, z ≤ M) ∧
    (∀ z ∈ reply, z ≤ M) := by
  obtain ⟨hVdrop, hRhoDrop, hM0Drop, hLamDrop,
    hWDrop, hXiDrop, hPriceDrop, hPositiveDrop⟩ := h.drop_formulas
  have hV : ∀ z ∈ h.afterV, z ≤ M := by
    intro z hz
    rw [hVdrop] at hz
    exact hwords z (List.mem_of_mem_drop hz)
  have hRho : ∀ z ∈ h.afterRho, z ≤ M := by
    intro z hz
    rw [hRhoDrop] at hz
    exact hV z (List.mem_of_mem_drop hz)
  have hM0 : ∀ z ∈ h.afterM0, z ≤ M := by
    intro z hz
    rw [hM0Drop] at hz
    exact hRho z (List.mem_of_mem_drop hz)
  have hLam : ∀ z ∈ h.afterLam, z ≤ M := by
    intro z hz
    rw [hLamDrop] at hz
    exact hM0 z (List.mem_of_mem_drop hz)
  have hW : ∀ z ∈ h.afterW, z ≤ M := by
    intro z hz
    rw [hWDrop] at hz
    exact hLam z (List.mem_of_mem_drop hz)
  have hXi : ∀ z ∈ h.afterXi, z ≤ M := by
    intro z hz
    rw [hXiDrop] at hz
    exact hW z (List.mem_of_mem_drop hz)
  have hPrice : ∀ z ∈ h.afterPrice, z ≤ M := by
    intro z hz
    rw [hPriceDrop] at hz
    exact hXi z (List.mem_of_mem_drop hz)
  have hReply : ∀ z ∈ reply, z ≤ M := by
    intro z hz
    rw [hPositiveDrop] at hz
    exact hPrice z (List.mem_of_mem_drop hz)
  exact ⟨hV, hRho, hM0, hLam, hW, hXi, hPrice, hReply⟩

/-- Every intermediate suffix is physically no longer than the first tape. -/
theorem SpernerQPPaddedKKTRawPayloadWitness.length_bounds
    {q : SpernerQPPaddedKKTQuery}
    {xs reply : List ℕ}
    (h : SpernerQPPaddedKKTRawPayloadWitness q xs reply) :
    h.afterV.length ≤ xs.length ∧
    h.afterRho.length ≤ xs.length ∧
    h.afterM0.length ≤ xs.length ∧
    h.afterLam.length ≤ xs.length ∧
    h.afterW.length ≤ xs.length ∧
    h.afterXi.length ≤ xs.length ∧
    h.afterPrice.length ≤ xs.length ∧
    reply.length ≤ xs.length := by
  obtain ⟨hV, hRho, hM0, hLam, hW, hXi, hPrice, hPositive⟩ :=
    h.drop_formulas
  simp only [hV, hRho, hM0, hLam, hW, hXi,
    hPrice, hPositive, List.length_drop]
  omega

end FairDivision.FE
