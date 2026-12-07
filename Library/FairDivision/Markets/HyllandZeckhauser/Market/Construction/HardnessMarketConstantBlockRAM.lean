import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# A counted constant block writer for market descriptor fields

Every non-wire buyer group and every good group has a constant role
code and owner vertex.  The same costed array pass fills any interval
whose target words are constant.  Wire targets use a separate neighbor
rank pass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketConstantBlockRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

/-- Store the fixed value and advance the descriptor cursor. -/
def putConstant (dst : String) : Com :=
  .seq
    (.store dst (.var "descriptor.i")
      (.var "descriptor.value"))
    (.assign "descriptor.i"
      (.add (.var "descriptor.i") (.lit 1)))

/-- Scan from the current cursor to the current block end. -/
def fillConstantBlock (dst : String) : Com :=
  .while
    (.lt (.var "descriptor.i") (.var "descriptor.end"))
    (putConstant dst)

theorem putConstant_run
    (dst : String) (target : List ℕ)
    (i v B : ℕ) (hN : target.length < B)
    (hi : i < target.length) (hvB : v < B)
    (hvalue : target[i] = v)
    (σ : Env)
    (hcursor : σ.vars "descriptor.i" = i)
    (hval : σ.vars "descriptor.value" = v)
    (hprefix : PrefixFilled target (σ.arrs dst) i) :
    ∃ τ, Run B (putConstant dst) σ τ 7 ∧
      PrefixFilled target (τ.arrs dst) (i + 1) ∧
      τ.vars "descriptor.i" = i + 1 ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hiB : i < B := hi.trans hN
  have hidx : (Expr.var "descriptor.i").evalB B σ =
      some i := by
    simpa only [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "descriptor.i")
        (by simpa only [hcursor] using hiB))
  have hvalueEval :
      (Expr.var "descriptor.value").evalB B σ =
        some v := by
    simpa only [hval] using
      (evalB_var (B := B) (σ := σ)
        (x := "descriptor.value")
        (by simpa only [hval] using hvB))
  have hiArr : i < (σ.arrs dst).length := by
    rw [hprefix.1]
    exact hi
  let υ := σ.setArr dst i v
  have hrStore : Run B
      (.store dst (.var "descriptor.i")
        (.var "descriptor.value")) σ υ 3 := by
    simpa [υ, Expr.size] using
      (Run.store hidx hvalueEval hiArr)
  have hprefixυ : PrefixFilled target
      (υ.arrs dst) (i + 1) := by
    simpa [υ, Env.setArr, hvalue] using
      (PrefixFilled.step target (σ.arrs dst)
        i hprefix hi)
  have hcursorυ : υ.vars "descriptor.i" = i := by
    simpa [υ] using hcursor
  have hnextB : i + 1 < B := by omega
  have hnextEval :
      (Expr.add (.var "descriptor.i") (.lit 1)).evalB B υ =
        some (i + 1) := by
    have hleft : (Expr.var "descriptor.i").evalB B υ =
        some i := by
      simpa only [hcursorυ] using
        (evalB_var (B := B) (σ := υ)
          (x := "descriptor.i")
          (by simpa only [hcursorυ] using hiB))
    have hright : (Expr.lit 1).evalB B υ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright
        (show Bop.add.apply i 1 < B by
          simpa only [Bop.apply_add] using hnextB))
  let τ := υ.setVar "descriptor.i" (i + 1)
  have hrInc : Run B
      (.assign "descriptor.i"
        (.add (.var "descriptor.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hnextEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [putConstant] using hrStore.seq hrInc
  · simpa [τ] using hprefixυ
  · simp [τ, Env.setVar]
  · exact (hrInc.frame_inp (by decide)).trans
      (hrStore.frame_inp (by simp [Com.reads]))
  · exact (hrInc.out_eq (by decide)).trans
      (hrStore.out_eq (by simp [Com.NoWrite]))

theorem fillConstantBlock_spec
    (dst : String) (target : List ℕ)
    (start finish v B : ℕ)
    (hN : target.length < B)
    (hstart : start ≤ finish)
    (hfinish : finish ≤ target.length)
    (hvB : v < B)
    (hblock : ∀ (i : ℕ) (hsi : start ≤ i)
      (hif : i < finish),
      target[i]'(by omega) = v) :
    Spec B
      (fun σ =>
        PrefixFilled target (σ.arrs dst) start ∧
        σ.vars "descriptor.i" = start ∧
        σ.vars "descriptor.end" = finish ∧
        σ.vars "descriptor.value" = v)
      (fillConstantBlock dst)
      (fun σ τ =>
        PrefixFilled target (τ.arrs dst) finish ∧
        τ.vars "descriptor.i" = finish ∧
        τ.vars "descriptor.end" = finish ∧
        τ.vars "descriptor.value" = v ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (11 * (finish - start) + 4) := by
  let I : Env → Prop := fun ρ =>
    PrefixFilled target (ρ.arrs dst)
      (ρ.vars "descriptor.i") ∧
    start ≤ ρ.vars "descriptor.i" ∧
    ρ.vars "descriptor.i" ≤ finish ∧
    ρ.vars "descriptor.end" = finish ∧
    ρ.vars "descriptor.value" = v
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "descriptor.i" < finish)
      (putConstant dst)
      (fun ρ υ => I υ ∧
        υ.vars "descriptor.i" =
          ρ.vars "descriptor.i" + 1)
      7 := by
    intro ρ ⟨⟨hprefix, hfrom, hto,
      hend, hval⟩, hlt⟩
    let i := ρ.vars "descriptor.i"
    have hi : i < target.length :=
      hlt.trans_le hfinish
    obtain ⟨υ, hr, hprefixυ, hnext,
      _, _⟩ :=
      putConstant_run dst target i v B hN hi hvB
        (hblock i hfrom hlt) ρ rfl hval hprefix
    have hendυ : υ.vars "descriptor.end" =
        finish := by
      rw [hr.frame_var "descriptor.end" (by simp [putConstant, Com.wvars])]
      exact hend
    have hvalυ : υ.vars "descriptor.value" =
        v := by
      rw [hr.frame_var "descriptor.value" (by simp [putConstant, Com.wvars])]
      exact hval
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨by simpa [hnext] using hprefixυ,
        by omega, by omega, hendυ, hvalυ⟩
    · simpa [i] using hnext
  have hxB : ∀ ρ, I ρ →
      ρ.vars "descriptor.i" < B := by
    intro ρ hI
    exact lt_of_le_of_lt hI.2.2.1
      (hfinish.trans_lt hN)
  have hmB : ∀ ρ, I ρ →
      ρ.vars "descriptor.end" < B := by
    intro ρ hI
    rw [hI.2.2.2.1]
    exact hfinish.trans_lt hN
  have hend : ∀ ρ, I ρ →
      ρ.vars "descriptor.end" = finish :=
    fun _ hI => hI.2.2.2.1
  have hle : ∀ ρ, I ρ →
      ρ.vars "descriptor.i" ≤ finish :=
    fun _ hI => hI.2.2.1
  have hpre : ∀ ρ,
      (PrefixFilled target (ρ.arrs dst) start ∧
        ρ.vars "descriptor.i" = start ∧
        ρ.vars "descriptor.end" = finish ∧
        ρ.vars "descriptor.value" = v) → I ρ := by
    intro ρ ⟨hp, hi, he, hv⟩
    exact ⟨by simpa [hi] using hp,
      by omega, by omega, he, hv⟩
  have hcost : ∀ (ρ : Env),
      (PrefixFilled target (ρ.arrs dst) start ∧
        ρ.vars "descriptor.i" = start ∧
        ρ.vars "descriptor.end" = finish ∧
        ρ.vars "descriptor.value" = v) →
      (7 + 4) * (finish - ρ.vars "descriptor.i") + 4 ≤
        11 * (finish - start) + 4 := by
    intro ρ ⟨_, hi, _, _⟩
    simp [hi]
  have hloop := Spec.forRange
    "descriptor.i" "descriptor.end" I
    finish 7 (11 * (finish - start) + 4)
    hxB hmB hend hle hstep hpre hcost
  intro σ hσ
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hloop σ hσ
  refine ⟨τ, ?_, ?_, hiτ,
    hIτ.2.2.2.1, hIτ.2.2.2.2, ?_, ?_⟩
  · simpa [fillConstantBlock] using hr
  · simpa [hiτ] using hIτ.1
  · exact hr.frame_inp (by simp [fillConstantBlock, putConstant, Com.reads])
  · exact hr.out_eq (by simp [fillConstantBlock, putConstant, Com.NoWrite])

end MarketConstantBlockRAM
end FairDivision.FE.Hardness
