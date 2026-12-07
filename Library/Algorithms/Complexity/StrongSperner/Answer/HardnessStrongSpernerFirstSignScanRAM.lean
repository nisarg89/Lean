import Mathlib.Data.List.GetD
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerComputableAnswer
import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Fixed first-sign scan for the paper's answer extraction

For a coordinate and requested sign, a finite producer prepares one bit
per numbered copy. A fixed RAM command then selects the first one bit,
with copy zero as its default. This is the same finite-search rule as
`firstGoodSignCopy?`; the array-construction and outer `2N` traversal
are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFirstSignScanRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The exact numeric hit table for one coordinate/sign request. -/
def signHitWords {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) : List ℕ :=
  List.ofFn fun k : Fin K =>
    if k ∈ good ∧ S.label (points k) i = sign then 1 else 0

theorem signHitWords_length {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) :
    (signHitWords S points good i sign).length = K := by
  simp [signHitWords]

theorem signHitWords_at {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) (k : Fin K) :
    (signHitWords S points good i sign).getD k.val 0 = 1 ↔
      k ∈ good ∧ S.label (points k) i = sign := by
  have hk : k.val < (signHitWords S points good i sign).length := by
    simpa [signHitWords] using k.isLt
  rw [List.getD_eq_getElem _ _ hk]
  simp [signHitWords]

theorem signHitWords_bounded {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) :
    ∀ v ∈ signHitWords S points good i sign, v ≤ 1 := by
  intro v hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  split <;> omega

/-- A one-bit hit table is exactly the predicate tested by the
finite first-good-copy selector. -/
theorem firstGoodSignCopy?_eq_hitFind
    {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool) :
    S.firstGoodSignCopy? points good i sign =
      (List.finRange K).find? (fun k =>
        decide ((signHitWords S points good i sign).getD k.val 0 = 1)) := by
  unfold StrongSpernerLabel.firstGoodSignCopy?
  congr 1
  funext k
  simp only [signHitWords_at S points good i sign k]

/-- Good-copy sign coverage guarantees that the physical scan has a
one-bit hit to find. -/
theorem signHitWords_has_one
    {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good)
    (i : Fin N) (sign : Bool) :
    ∃ k : Fin K,
      (signHitWords S points good i sign).getD k.val 0 = 1 := by
  obtain ⟨k, hk, hlabel⟩ := hgood.2 i sign
  exact ⟨k, (signHitWords_at S points good i sign k).2
    ⟨hk, hlabel⟩⟩

/-- A fixed branch that stores the first observed hit only. -/
def selectHit : Com :=
  .ite (.eq (.var "sign.found") (.lit 0))
    (.ite (.eq (.var "sign.hit") (.lit 1))
      (.seq (.assign "sign.best" (.var "sign.cursor"))
        (.assign "sign.found" (.lit 1)))
      .skip)
    .skip

/-- The physical scan reads a hit, conditionally records its index,
then advances the cursor. -/
def scanHitStep : Com :=
  .seq (.assign "sign.hit"
      (.get "sign.hits" (.var "sign.cursor")))
    (.seq selectHit
      (.assign "sign.cursor"
        (.add (.var "sign.cursor") (.lit 1))))

/-- The same command scans every table length. -/
def scanFirstHit : Com :=
  .seq (.assign "sign.found" (.lit 0))
    (.seq (.assign "sign.best" (.lit 0))
      (.seq (.assign "sign.cursor" (.lit 0))
        (.while
          (.lt (.var "sign.cursor")
            (.var "sign.count"))
          scanHitStep)))


/-- The conditional selection is a fixed-size RAM fragment. -/
theorem selectHit_run
    (B i h : ℕ) (ρ : Env)
    (hB : 3 < B) (hiB : i < B) (hhB : h < B)
    (hfoundB : ρ.vars "sign.found" < B)
    (hi : ρ.vars "sign.cursor" = i)
    (hh : ρ.vars "sign.hit" = h) :
    ∃ κ t, Run B selectHit ρ κ t ∧ t ≤ 12 ∧
      κ = if ρ.vars "sign.found" = 0 ∧ h = 1 then
        (ρ.setVar "sign.best" i).setVar "sign.found" 1
      else ρ := by
  have eFound :
      (Cond.eq (.var "sign.found") (.lit 0)).evalB B ρ =
        some (decide (ρ.vars "sign.found" = 0)) :=
    evalB_condEq
      (evalB_var hfoundB)
      (evalB_lit (by omega : 0 < B))
  have hitValue : (Expr.var "sign.hit").evalB B ρ = some h := by
    simpa only [hh] using
      (evalB_var (B := B) (σ := ρ) (x := "sign.hit") (by simpa only [hh] using hhB))
  have eHit :
      (Cond.eq (.var "sign.hit") (.lit 1)).evalB B ρ =
        some (decide (h = 1)) :=
    evalB_condEq hitValue (evalB_lit (by omega : 1 < B))
  by_cases hf : ρ.vars "sign.found" = 0
  · by_cases hhit : h = 1
    · have ecursor : (Expr.var "sign.cursor").evalB B ρ = some i := by
        simpa [hi] using
          (evalB_var (B := B) (σ := ρ) (x := "sign.cursor")
            (by simpa [hi] using hiB))
      let υ := ρ.setVar "sign.best" i
      have rbest : Run B
          (.assign "sign.best" (.var "sign.cursor")) ρ υ 2 := by
        simpa [υ, Expr.size] using Run.assign ecursor
      let κ := υ.setVar "sign.found" 1
      have rfound : Run B (.assign "sign.found" (.lit 1))
          υ κ 2 := by
        simpa [κ, Expr.size] using
          Run.assign (evalB_lit (by omega : 1 < B))
      refine ⟨κ, 12, ?_, by omega, ?_⟩
      · unfold selectHit
        exact Run.ite_true (by simpa only [hf, decide_true] using eFound)
          (Run.ite_true (by simpa only [hhit, decide_true] using eHit) (rbest.seq rfound))
      · simp [κ, υ, hf, hhit]
    · have rskip : Run B Com.skip ρ ρ 1 := Run.skip
      refine ⟨ρ, 9, ?_, by omega, ?_⟩
      · unfold selectHit
        exact Run.ite_true (by simpa only [hf, decide_true] using eFound)
          (Run.ite_false (by simpa only [hhit, decide_false] using eHit) rskip)
      · simp [hf, hhit]
  · have rskip : Run B Com.skip ρ ρ 1 := Run.skip
    refine ⟨ρ, 5, ?_, by omega, ?_⟩
    · unfold selectHit
      exact Run.ite_false (by simpa only [hf, decide_false] using eFound) rskip
    · simp [hf]

/-- A represented prefix has either no hit, or a valid remembered hit. -/
def ScanInvariant (hits : List ℕ) (K : ℕ)
    (σ : Env) : Prop :=
  σ.arrs "sign.hits" = hits ∧
  σ.vars "sign.cursor" ≤ K ∧
  σ.vars "sign.count" = K ∧
  (if σ.vars "sign.found" = 0 then
      ∀ j < σ.vars "sign.cursor", hits.getD j 0 ≠ 1
    else
      σ.vars "sign.found" = 1 ∧
      σ.vars "sign.best" < σ.vars "sign.cursor" ∧
      hits.getD (σ.vars "sign.best") 0 = 1)


/-- One scan iteration preserves the represented-prefix invariant. -/
theorem scanHitStep_spec
    (B K : ℕ) (hits : List ℕ)
    (hB : 3 < B) (hKB : K < B)
    (hlen : hits.length = K)
    (hbits : ∀ v ∈ hits, v ≤ 1) :
    Spec B
      (fun σ => ScanInvariant hits K σ ∧
        σ.vars "sign.cursor" < K)
      scanHitStep
      (fun σ τ => ScanInvariant hits K τ ∧
        τ.vars "sign.cursor" =
          σ.vars "sign.cursor" + 1)
      20 := by
  intro σ ⟨⟨harr, hle, hcount, hchoice⟩, hlt⟩
  let i := σ.vars "sign.cursor"
  let h := hits.getD i 0
  have hi : i < hits.length := by omega
  have hiB : i < B := hlt.trans hKB
  have hi1B : i + 1 < B := by omega
  have hget : (σ.arrs "sign.hits")[i]? = some h := by
    simp [harr, h, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem _ _ hi]
  have hhBound : h ≤ 1 := by
    have hmem : hits[i] ∈ hits := List.getElem_mem hi
    simpa only [h, List.getD_eq_getElem _ _ hi] using hbits hits[i] hmem
  have hhB : h < B := by omega
  have eidx : (Expr.var "sign.cursor").evalB B σ = some i := by
    simpa [i] using
      (evalB_var (B := B) (σ := σ)
        (x := "sign.cursor") hiB)
  have eHit :
      (Expr.get "sign.hits" (.var "sign.cursor")).evalB B σ =
        some h := evalB_get eidx hget hhB
  let ρ := σ.setVar "sign.hit" h
  have rload : Run B
      (.assign "sign.hit"
        (.get "sign.hits" (.var "sign.cursor")))
      σ ρ 3 := by
    simpa [ρ, Expr.size] using Run.assign eHit
  have hfoundB : ρ.vars "sign.found" < B := by
    by_cases hf : σ.vars "sign.found" = 0
    · simp [ρ, hf]
      omega
    · have hselected :
          σ.vars "sign.found" = 1 ∧
          σ.vars "sign.best" < i ∧
          hits.getD (σ.vars "sign.best") 0 = 1 := by
        simpa [hf, i] using hchoice
      have hfound : σ.vars "sign.found" = 1 := hselected.1
      simp [ρ, hfound]
      omega
  obtain ⟨κ, t, rselect, ht, hκ⟩ :=
    selectHit_run B i h ρ hB hiB hhB hfoundB
      (by simp [ρ, i]) (by simp [ρ])
  have hiκ : κ.vars "sign.cursor" = i := by
    rw [hκ]
    by_cases hf : σ.vars "sign.found" = 0
    · by_cases hh : h = 1
      · simp [ρ, hf, hh, i]
      · simp [ρ, hf, hh, i]
    · simp [ρ, hf, i]
  have eidxκ : (Expr.var "sign.cursor").evalB B κ = some i := by
    simpa [hiκ] using
      (evalB_var (B := B) (σ := κ)
        (x := "sign.cursor") (by simpa [hiκ] using hiB))
  have eone : (Expr.lit 1).evalB B κ = some 1 :=
    evalB_lit (by omega)
  have enext :
      (Expr.add (.var "sign.cursor") (.lit 1)).evalB B κ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eidxκ eone hi1B)
  let τ := κ.setVar "sign.cursor" (i + 1)
  have rinc : Run B
      (.assign "sign.cursor"
        (.add (.var "sign.cursor") (.lit 1)))
      κ τ 4 := by
    simpa [τ, Expr.size] using Run.assign enext
  have hrun : Run B scanHitStep σ τ (3 + t + 4) := by
    simpa [scanHitStep, Nat.add_assoc] using
      rload.seq (rselect.seq rinc)
  have harrτ : τ.arrs "sign.hits" = hits := by
    have heq : τ.arrs = σ.arrs :=
      hrun.frame_arrs_eqOn (by decide)
    simpa [heq] using harr
  have hcountτ : τ.vars "sign.count" = K := by
    rw [hrun.frame_var "sign.count" (by decide)]
    exact hcount
  have hchoiceτ :
      if τ.vars "sign.found" = 0 then
        ∀ j < τ.vars "sign.cursor", hits.getD j 0 ≠ 1
      else
        τ.vars "sign.found" = 1 ∧
        τ.vars "sign.best" < τ.vars "sign.cursor" ∧
        hits.getD (τ.vars "sign.best") 0 = 1 := by
    by_cases hf : σ.vars "sign.found" = 0
    · have hnone : ∀ j < i, hits.getD j 0 ≠ 1 := by
        simpa [hf, i] using hchoice
      by_cases hh : h = 1
      · have hnew : i < i + 1 ∧
            hits.getD i 0 = 1 :=
          ⟨by omega, by simpa [h] using hh⟩
        simpa [τ, hκ, ρ, hf, hh, i] using hnew
      · have hnone' : ∀ j < i + 1,
            hits.getD j 0 ≠ 1 := by
          intro j hj
          by_cases hji : j < i
          · exact hnone j hji
          · have hji' : j = i := by omega
            simpa [hji', h] using hh
        simpa [τ, hκ, ρ, hf, hh, i] using hnone'
    · have hselected :
          σ.vars "sign.found" = 1 ∧
          σ.vars "sign.best" < i ∧
          hits.getD (σ.vars "sign.best") 0 = 1 := by
        simpa [hf, i] using hchoice
      simpa [τ, hκ, ρ, hf, i] using
        (show σ.vars "sign.found" = 1 ∧
          σ.vars "sign.best" < i + 1 ∧
          hits.getD (σ.vars "sign.best") 0 = 1 from
          ⟨hselected.1, by omega, hselected.2.2⟩)
  refine ⟨τ, hrun.mono (by omega), ?_, ?_⟩
  · exact ⟨harrτ, by simp [τ]; omega,
      hcountτ, hchoiceτ⟩
  · simp [τ, i]


/-- The fixed scan starts from zero and traverses the complete hit array.
Its RAM cost is linear in the number of numbered copies. -/
theorem scanFirstHit_spec
    (B K : ℕ) (hits : List ℕ)
    (hB : 3 < B) (hKB : K < B)
    (hlen : hits.length = K)
    (hbits : ∀ v ∈ hits, v ≤ 1) :
    Spec B
      (fun σ =>
        σ.arrs "sign.hits" = hits ∧
        σ.vars "sign.count" = K)
      scanFirstHit
      (fun _ τ =>
        ScanInvariant hits K τ ∧
        τ.vars "sign.cursor" = K)
      (24 * K + 10) := by
  intro σ ⟨harr, hcount⟩
  let I := ScanInvariant hits K
  have hstep := scanHitStep_spec B K hits hB hKB hlen hbits
  have hle : ∀ ρ, I ρ → ρ.vars "sign.cursor" ≤ K :=
    fun _ h => h.2.1
  have hlimit : ∀ ρ, I ρ →
      ρ.vars "sign.count" = K :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero
    "sign.cursor" "sign.count" I K 20
    hKB hle hlimit hstep
  let υ := σ.setVar "sign.found" 0
  have rfound : Run B
      (.assign "sign.found" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  let θ := υ.setVar "sign.best" 0
  have rbest : Run B
      (.assign "sign.best" (.lit 0)) υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  have hpre : I (θ.setVar "sign.cursor" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [θ, υ] using harr
    · simp
    · simpa [θ, υ] using hcount
    · simp [θ, υ]
  obtain ⟨τ, hrLoop, hIτ, hcursor⟩ := hloop θ hpre
  refine ⟨τ, ?_, hIτ, hcursor⟩
  rw [show 24 * K + 10 = 2 + (2 + ((20 + 4) * K + 6)) by omega]
  exact rfound.seq (rbest.seq hrLoop)

/-- If a hit exists, the completed physical scan cannot return its
zero/default branch. -/
theorem scanFirstHit_found_of_exists
    (hits : List ℕ) (K : ℕ) (τ : Env)
    (hscan : ScanInvariant hits K τ)
    (hcursor : τ.vars "sign.cursor" = K)
    (hexists : ∃ j < K, hits.getD j 0 = 1) :
    τ.vars "sign.found" = 1 := by
  rcases hscan with ⟨_, _, _, hchoice⟩
  by_cases hf : τ.vars "sign.found" = 0
  · have hnone : ∀ j < K, hits.getD j 0 ≠ 1 := by
      simpa [hf, hcursor] using hchoice
    obtain ⟨j, hj, hh⟩ := hexists
    exact False.elim ((hnone j hj) hh)
  · have hselected :
        τ.vars "sign.found" = 1 ∧
        τ.vars "sign.best" < τ.vars "sign.cursor" ∧
        hits.getD (τ.vars "sign.best") 0 = 1 := by
      simpa [hf] using hchoice
    exact hselected.1

/-- The selected hit is semantically a good copy of the requested sign.
This final implication needs only validity, not a proof that it is the
first such copy; the manuscript's answer relation accepts either. -/
theorem selectedSign_sound
    {N M K : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (i : Fin N) (sign : Bool)
    (σ : Env)
    (hscan : ScanInvariant
      (signHitWords S points good i sign) K σ)
    (hfinish : σ.vars "sign.cursor" = K)
    (hfound : σ.vars "sign.found" = 1) :
    ∃ k : Fin K,
      k.val = σ.vars "sign.best" ∧
      k ∈ good ∧ S.label (points k) i = sign := by
  rcases hscan with ⟨_, _, _, hchoice⟩
  simp [hfound] at hchoice
  obtain ⟨hbest, hhit⟩ := hchoice
  have hbestK : σ.vars "sign.best" < K := by
    simpa [hfinish] using hbest
  let k : Fin K := ⟨σ.vars "sign.best", hbestK⟩
  refine ⟨k, rfl, ?_⟩
  exact (signHitWords_at S points good i sign k).mp hhit


/-- On a genuine good-copy table, the fixed scan returns a copy with
the desired coordinate sign. -/
theorem scanFirstHit_goodCopy_sound
    {N M K B : ℕ}
    (S : StrongSpernerLabel N M)
    (points : Fin K → Fin N → Fin M)
    (good : Finset (Fin K))
    (hgood : S.GoodCopiesSolve points good)
    (i : Fin N) (sign : Bool)
    (hB : 3 < B) (hKB : K < B)
    (σ : Env)
    (harr : σ.arrs "sign.hits" =
      signHitWords S points good i sign)
    (hcount : σ.vars "sign.count" = K) :
    ∃ τ,
      Run B scanFirstHit σ τ (24 * K + 10) ∧
      ∃ k : Fin K,
        k.val = τ.vars "sign.best" ∧
        k ∈ good ∧ S.label (points k) i = sign := by
  let hits := signHitWords S points good i sign
  obtain ⟨τ, hr, hscan, hcursor⟩ :=
    (scanFirstHit_spec B K hits hB hKB
      (signHitWords_length S points good i sign)
      (signHitWords_bounded S points good i sign)) σ
      ⟨harr, hcount⟩
  obtain ⟨k, hk⟩ :=
    signHitWords_has_one S points good hgood i sign
  have hfound : τ.vars "sign.found" = 1 :=
    scanFirstHit_found_of_exists hits K τ hscan hcursor
      ⟨k.val, k.isLt, hk⟩
  exact ⟨τ, hr,
    selectedSign_sound S points good i sign τ
      hscan hcursor hfound⟩

end StrongSpernerFirstSignScanRAM
end FairDivision.FE.Hardness
