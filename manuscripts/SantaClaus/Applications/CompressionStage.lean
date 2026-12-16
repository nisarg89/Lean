import SantaClaus.Applications.CompressionAttempts
import SantaClaus.Applications.CompressionAccess

/-! Finite polynomial-time execution of one trial with a fixed
decision budget and the same random bits at each prefix. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity PrimeCompression
open scoped Classical

def QueryFP := ∀ {x seed w : Word → Word} {j : Word → ℕ},
  x ∈ FP → seed ∈ FP → w ∈ FP → UnaryFn j →
    (fun z => ((read (x z)).query (seed z) (w z) (j z)).bits) ∈ FP

def CertifyFP := ∀ {x w : Word → Word},
  x ∈ FP → w ∈ FP → FPPred (fun z => certify (read (x z)) (w z))

variable {x seed w c : Word → Word} {b : Word → ℕ} {F : Stage}

-- uses: budget_fp
theorem seed_fp (hx : x ∈ FP) :
    UnaryFn (fun z => seedBits (read (x z)).budget) := by
  exact ((UnaryFn.const 5).mul (budget_fp hx)).add (UnaryFn.const 8)

-- uses: tag_fp d_fp budget_fp seed_fp
theorem coins_fp (hx : x ∈ FP) :
    UnaryFn (fun z => (read (x z)).coins) := by
  exact UnaryFn.ite (FPPred.eq (tag_fp hx) (UnaryFn.const 2))
    (((budget_fp hx).add (UnaryFn.const 4)).mul (d_fp hx)) (seed_fp hx)

-- uses: d_fp budget_fp
theorem direct_fp (ha : CertifyFP) (hx : x ∈ FP) :
    FPPred (fun z => direct (read (x z))) := by
  have ht := toBitsLE_mem_FP (budget_fp hx).lift UnaryFn.index
  have h := ha (mem_FP_comp pairFst_mem_FP hx) ht
  refine (FPPred.exists_lt ((UnaryFn.const 2).powMin (budget_fp hx) (d_fp hx)) h).of_iff fun z => ?_
  simp only [direct,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

-- uses: k_fp
theorem poll_fp (hq : QueryFP) (hf : StageFP F)
    (hx : x ∈ FP) (hs : seed ∈ FP) (hw : w ∈ FP) (hc : c ∈ FP) (hb : UnaryFn b) :
    (fun z => [poll (read (x z)) F (b z) (seed z) (c z) (w z)]) ∈ FP := by
  have hq' := hq (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hs)
    (mem_FP_comp pairFst_mem_FP hw) UnaryFn.index
  have hh := hf hq' hb.lift (mem_FP_comp pairFst_mem_FP hc)
  have he := FPPred.exists_lt ((k_fp hx).add (UnaryFn.const 1)) (stackObservation_fp hh (some true))
  apply mem_FP_of_eq he.flag_mem_FP
  intro z
  simp only [poll,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  congr 2
  apply propext
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  cases ((F _ (b z) (c z))) <;> simp

-- uses: walk_fp budget_fp poll_fp
theorem search_fp (ha : CertifyFP) (hq : QueryFP) (hf : StageFP F)
    (hx : x ∈ FP) (hs : seed ∈ FP) (hc : c ∈ FP) (hb : UnaryFn b) :
    FPPred (fun z => search (read (x z)) F (b z) (seed z) (c z)) := by
  apply ha hx
  apply walk_fp (budget_fp hx)
  intro z t hz ht
  exact poll_fp hq hf (mem_FP_comp hz hx) (mem_FP_comp hz hs) ht
    (mem_FP_comp hz hc) (hb.comp hz)

-- uses: search_fp direct_fp budget_fp d_fp coins_fp enabled_fp
theorem attempt_fp (ha : CertifyFP) (hq : QueryFP) (hf : StageFP F) :
    PaddedTestFP (attempt F) := by
  intro x c b hx hb hc
  have hd := FPPred.le ((UnaryFn.const 2).powMin (budget_fp hx)
    ((d_fp hx).add (UnaryFn.const 1))) (d_fp hx)
  have hs := search_fp ha hq hf hx (take_mem_FP hc (coins_fp hx))
    (drop_mem_FP hc (coins_fp hx)) hb
  have ht := (enabled_fp hx).and ((hd.and (direct_fp ha hx)).or (hd.not.and hs))
  suffices h : FPPred (fun z => attempt F (x z) (b z) (c z) = true) from by
    simpa using h.flag_mem_FP
  apply ht.of_iff
  intro z
  simp only [attempt,decide_eq_true_eq,min_le_iff]
  by_cases h : 2^(read (x z)).budget ≤ (read (x z)).d <;> simp [h]

end SantaClaus.Compression
