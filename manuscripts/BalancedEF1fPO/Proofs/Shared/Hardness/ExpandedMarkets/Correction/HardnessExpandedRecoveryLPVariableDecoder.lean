import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Shared variable decoder for source-allocation recovery LPs

The two classifiers have the same four bounded assignments for decoding a
matrix column into its bank and row-major cell. The exact prefix leaves all
of the row and input registers available to the classifier's row branches.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.RecoveryLPVariableDecoder

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The matrix prefix common to both fixed LP classifiers. -/
def program : Com :=
  .seq (.assign "fe.var.slack" (.div (.var "fe.col") (.var "fe.n2")))
    (.seq (.assign "fe.var.entry"
      (.sub (.var "fe.col") (.mul (.var "fe.var.slack") (.var "fe.n2"))))
      (.seq (.assign "fe.var.i" (.div (.var "fe.var.entry") (.var "fe.n")))
        (.assign "fe.var.g"
          (.sub (.var "fe.var.entry") (.mul (.var "fe.var.i") (.var "fe.n"))))))

/-- The cell within the entry or surplus bank. -/
def cell (n col : ℕ) : ℕ := if n * n ≤ col then col - n * n else col

/-- Under the two-bank bound the quotient is the bank bit and the remainder
is the cell within that bank. -/
theorem bank_and_cell (n col : ℕ) (hn : 0 < n) (hc : col < n * n + n * n) :
    col / (n * n) = (if n * n ≤ col then 1 else 0) ∧
      col % (n * n) = cell n col ∧ cell n col < n * n := by
  have hn2 : 0 < n * n := Nat.mul_pos hn hn
  have hquotient : col / (n * n) = if n * n ≤ col then 1 else 0 := by
    split
    · rename_i h
      have hlo : 1 ≤ col / (n * n) := (Nat.le_div_iff_mul_le hn2).2 (by simpa using h)
      have hhi : col / (n * n) < 2 := (Nat.div_lt_iff_lt_mul hn2).2 (by omega)
      omega
    · rename_i h
      exact Nat.div_eq_of_lt (Nat.lt_of_not_ge h)
  have hcell : col % (n * n) = cell n col := by
    rw [Nat.mod_eq_sub_mul_div, hquotient, cell]
    split <;> simp
  exact ⟨hquotient, hcell, hcell ▸ Nat.mod_lt _ hn2⟩

/-- The bounded four-assignment prefix produces the exact bank and cell. -/
theorem program_spec (B n col : ℕ) (hn : 0 < n)
    (hc : col < n * n + n * n) (hn2B : n * n < B) (hcolB : col < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.n2" = n * n ∧ σ.vars "fe.col" = col)
      program
      (fun _ τ => τ.vars "fe.var.slack" = (if n * n ≤ col then 1 else 0) ∧
        τ.vars "fe.var.entry" = cell n col ∧
        τ.vars "fe.var.i" = cell n col / n ∧ τ.vars "fe.var.g" = cell n col % n)
      20 := by
  obtain ⟨hBank, hCell, _⟩ := bank_and_cell n col hn hc
  have hnB : n < B := (Nat.le_mul_of_pos_right _ hn).trans_lt hn2B
  have hRemainder (a k : ℕ) : a - (a / k) * k = a % k := by
    rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm k]
  intro σ hσ
  have evalRegister {env : Env} {x : String} {v : ℕ} (heq : env.vars x = v) (hB : v < B) :
      (Expr.var x).evalB B env = some v := by
    simpa only [heq] using (evalB_var (B := B) (σ := env) (x := x) (heq ▸ hB))
  let bank := col / (n * n)
  let first := σ.setVar "fe.var.slack" bank
  have hBankWidth : bank < B := (Nat.div_le_self _ _).trans_lt hcolB
  have hBankRun : Run B (.assign "fe.var.slack" (.div (.var "fe.col") (.var "fe.n2")))
      σ first 4 := by
    apply Run.assign
    simpa only [Bop.apply_div, bank] using
      (evalB_bin (op := .div) (evalRegister hσ.2.2 hcolB) (evalRegister hσ.2.1 hn2B) hBankWidth)
  let entry := col % (n * n)
  let second := first.setVar "fe.var.entry" entry
  have hEntryWidth : entry < B := (Nat.mod_le _ _).trans_lt hcolB
  have hOffsetWidth : bank * (n * n) < B := (Nat.div_mul_le_self _ _).trans_lt hcolB
  have hOffset : (Expr.mul (.var "fe.var.slack") (.var "fe.n2")).evalB B first =
      some (bank * (n * n)) := by
    simpa only [Bop.apply_mul] using (evalB_bin (op := .mul)
      (evalRegister (show first.vars "fe.var.slack" = bank by simp [first]) hBankWidth)
      (evalRegister (show first.vars "fe.n2" = n * n by simpa [first] using hσ.2.1) hn2B)
      hOffsetWidth)
  have hEntryRun : Run B (.assign "fe.var.entry"
      (.sub (.var "fe.col") (.mul (.var "fe.var.slack") (.var "fe.n2")))) first second 6 := by
    apply Run.assign
    have hSubWidth : col - bank * (n * n) < B := (Nat.sub_le _ _).trans_lt hcolB
    simpa only [Bop.apply_sub, bank, hRemainder, entry] using
      (evalB_bin (op := .sub)
        (evalRegister (show first.vars "fe.col" = col by simpa [first] using hσ.2.2) hcolB)
        hOffset hSubWidth)
  let agent := entry / n
  let third := second.setVar "fe.var.i" agent
  have hAgentWidth : agent < B := (Nat.div_le_self _ _).trans_lt hEntryWidth
  have hAgentRun : Run B (.assign "fe.var.i" (.div (.var "fe.var.entry") (.var "fe.n")))
      second third 4 := by
    apply Run.assign
    simpa only [Bop.apply_div, agent] using (evalB_bin (op := .div)
      (evalRegister (show second.vars "fe.var.entry" = entry by simp [second]) hEntryWidth)
      (evalRegister (show second.vars "fe.n" = n by simpa [first, second] using hσ.1) hnB)
      hAgentWidth)
  let output := third.setVar "fe.var.g" (entry % n)
  have hRowWidth : agent * n < B := (Nat.div_mul_le_self _ _).trans_lt hEntryWidth
  have hRow : (Expr.mul (.var "fe.var.i") (.var "fe.n")).evalB B third = some (agent * n) := by
    simpa only [Bop.apply_mul] using (evalB_bin (op := .mul)
      (evalRegister (show third.vars "fe.var.i" = agent by simp [third]) hAgentWidth)
      (evalRegister (show third.vars "fe.n" = n by simpa [first, second, third] using hσ.1) hnB)
      hRowWidth)
  have hGoodRun : Run B (.assign "fe.var.g"
      (.sub (.var "fe.var.entry") (.mul (.var "fe.var.i") (.var "fe.n")))) third output 6 := by
    apply Run.assign
    have hSubWidth : entry - agent * n < B := (Nat.sub_le _ _).trans_lt hEntryWidth
    simpa only [Bop.apply_sub, agent, hRemainder] using (evalB_bin (op := .sub)
      (evalRegister (show third.vars "fe.var.entry" = entry by simp [third, second]) hEntryWidth)
      hRow hSubWidth)
  exact ⟨output, hBankRun.seq (hEntryRun.seq (hAgentRun.seq hGoodRun)), by
    simp [output, third, second, first, agent, entry, bank, hBank, hCell]⟩

end FairDivision.FE.Hardness.RecoveryLPVariableDecoder
