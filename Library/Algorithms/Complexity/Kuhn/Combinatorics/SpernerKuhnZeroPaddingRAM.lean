import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnFixedWidthReadRAM
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Total counted check of canonical zero padding

This command consumes actual Boolean tape cells. It does not assume that
padding is canonical. An arbitrary following natural-word suffix and the
entire array store are preserved.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnZeroPaddingRAM

open FairDivision.FE Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def step : Com :=
  .seq (.read "padding.bit")
    (.seq (.ite (.eq (.var "padding.bit") (.lit 0)) .skip
      (.assign "padding.valid" (.lit 0)))
      (.assign "padding.i" (.add (.var "padding.i") (.lit 1))))

def scan : Com :=
  .while (.lt (.var "padding.i") (.var "padding.count")) step

def program : Com :=
  .seq (.assign "padding.valid" (.lit 1))
    (.seq (.assign "padding.i" (.lit 0)) scan)

/-- The suffix theorem keeps an arbitrary incoming success proposition. -/
theorem scan_run (bits : List Bool) (tail : List ℕ) (i B : ℕ)
    (G : Prop) [Decidable G] (hB : i + bits.length + 4 < B)
    (σ : Env) (hi : σ.vars "padding.i" = i)
    (hc : σ.vars "padding.count" = i + bits.length)
    (hv : σ.vars "padding.valid" = (if G then 1 else 0))
    (hin : σ.inp = bitWords bits ++ tail) :
    ∃ τ, Run B scan σ τ (18 * bits.length + 4) ∧
      τ.vars "padding.valid" = (if G ∧ bits.all Bool.not = true then 1 else 0) ∧
      τ.vars "padding.i" = i + bits.length ∧
      τ.vars "padding.count" = i + bits.length ∧
      τ.inp = tail ∧ τ.out = σ.out ∧ τ.arrs = σ.arrs := by
  induction bits generalizing i G σ with
  | nil =>
      have hI : (Expr.var "padding.i").evalB B σ = some i :=
        (evalB_var_iff).mpr ⟨hi.symm, by rw [hi]; omega⟩
      have hC : (Expr.var "padding.count").evalB B σ = some i :=
        (evalB_var_iff).mpr ⟨by simpa using hc.symm, by rw [hc]; simpa using (show i < B by omega)⟩
      have hcond : (Cond.lt (.var "padding.i") (.var "padding.count")).evalB B σ =
          some false := by
        simpa using evalB_condLt hI hC
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · simpa [scan,Cond.size,Expr.size] using (Run.while_false (c := step) hcond)
      · simpa using hv
      · simpa using hi
      · simpa using hc
      · simpa [bitWords] using hin
  | cons b rest ih =>
      let G' := G ∧ b = false
      have hbody : Spec B (fun ρ => ρ = σ) step
          (fun _ υ => υ.vars "padding.i" = i + 1 ∧
            υ.vars "padding.valid" = (if G' then 1 else 0) ∧
            υ.inp = bitWords rest ++ tail) 14 := by
        intro ρ hρ; subst ρ
        unfold step
        run_vcg
        all_goals cases b <;> simp_all [bitWords,bitWord,G',Env.setVar]
        all_goals try split_ifs at *
        all_goals try simp_all
        all_goals omega
      obtain ⟨υ, hr, hiυ, hvυ, hinυ⟩ := hbody σ rfl
      have hcυ : υ.vars "padding.count" = i + 1 + rest.length := by
        rw [hr.frame_var _ (by decide),hc]
        simp; omega
      obtain ⟨τ, ht, hvτ, hiτ, hcτ, hinτ, houtτ, harrτ⟩ :=
        ih (i + 1) G' (by simp at hB; omega) υ hiυ hcυ hvυ hinυ
      have hI : (Expr.var "padding.i").evalB B σ = some i :=
        (evalB_var_iff).mpr ⟨hi.symm, by rw [hi]; omega⟩
      have hC : (Expr.var "padding.count").evalB B σ = some (i + (b :: rest).length) :=
        (evalB_var_iff).mpr ⟨hc.symm, by rw [hc]; omega⟩
      have hcond : (Cond.lt (.var "padding.i") (.var "padding.count")).evalB B σ =
          some true := by
        simpa [show i < i + (b :: rest).length by simp] using evalB_condLt hI hC
      have hall : Run B scan σ τ (18 * (b :: rest).length + 4) := by
        obtain ⟨kb,hkb,hbr⟩ := hr
        obtain ⟨kt,hkt,htr⟩ := ht
        refine ⟨4 + kb + kt, ?_, .while_true hcond hbr htr⟩
        simp only [List.length_cons] at *
        omega
      refine ⟨τ,hall,?_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hiτ,
        by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcτ,hinτ,?_,?_⟩
      · cases b <;> simpa [G',and_assoc] using hvτ
      · exact houtτ.trans (hr.out_eq (by decide))
      · exact harrτ.trans (hr.frame_arrs_eqOn (by decide))

/-- Exact zero-padding success, even when some padding bit is nonzero. -/
theorem program_spec (bits : List Bool) (tail : List ℕ) (B : ℕ)
    (hB : bits.length + 4 < B) :
    Spec B (fun σ => σ.vars "padding.count" = bits.length ∧
      σ.inp = bitWords bits ++ tail)
      program
      (fun σ τ => τ.vars "padding.valid" = (if bits.all Bool.not then 1 else 0) ∧
        τ.vars "padding.i" = bits.length ∧ τ.vars "padding.count" = bits.length ∧
        τ.inp = tail ∧ τ.out = σ.out ∧ τ.arrs = σ.arrs)
      (18 * bits.length + 8) := by
  intro σ ⟨hc,hin⟩
  let υ := σ.setVar "padding.valid" 1
  let ρ := υ.setVar "padding.i" 0
  have hv : Run B (.assign "padding.valid" (.lit 1)) σ υ 2 := by
    exact Run.assign (x := "padding.valid")
      (evalB_lit (B := B) (σ := σ) (n := 1) (by omega))
  have hi : Run B (.assign "padding.i" (.lit 0)) υ ρ 2 := by
    exact Run.assign (x := "padding.i")
      (evalB_lit (B := B) (σ := υ) (n := 0) (by omega))
  obtain ⟨τ,hr,hvalid,hindex,hcount,hinτ,hout,harr⟩ :=
    scan_run bits tail 0 B True (by simpa using hB) ρ
      (by simp [ρ]) (by simpa [ρ,υ] using hc) (by simp [ρ,υ])
      (by simpa [ρ,υ] using hin)
  refine ⟨τ,?_,by simpa using hvalid,by simpa using hindex,by simpa using hcount,
    hinτ,?_,?_⟩
  · have hClock : 2 + (2 + (18 * bits.length + 4)) = 18 * bits.length + 8 := by omega
    simpa only [program,hClock] using hv.seq (hi.seq hr)
  · simpa [ρ,υ] using hout
  · simpa [ρ,υ] using harr

/-- A true padding flag is exactly equality with a zero word of this width. -/
theorem all_not_iff (bits : List Bool) :
    bits.all Bool.not = true ↔ bits = List.replicate bits.length false := by
  simpa only [List.all_eq_true,Bool.not_eq_true'] using
    (List.eq_replicate_length (l := bits) (a := false)).symm

end FairDivision.FE.SpernerKuhnZeroPaddingRAM
