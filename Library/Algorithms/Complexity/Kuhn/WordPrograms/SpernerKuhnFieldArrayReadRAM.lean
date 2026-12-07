import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnFixedWidthReadRAM
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# One counted reader for arrays of padded binary fields

Both Kuhn coordinate arrays and forward-permutation arrays use this same
source command. The count and field width are data registers. The proof
retains an arbitrary following natural-word tape, so a cell payload can be
followed by its canonical padding, another state, or the valuation context.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnFieldArrayReadRAM

open FairDivision.FE Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnFixedWidthBitsRAM

/-- Literal Boolean serialization, with a fixed width for every entry. -/
def fields (w : ℕ) (xs : List ℕ) : List Bool :=
  xs.flatMap (fun x => bits x w)

@[simp] theorem fields_nil (w : ℕ) : fields w [] = [] := rfl
@[simp] theorem fields_cons (w x : ℕ) (xs : List ℕ) :
    fields w (x :: xs) = bits x w ++ fields w xs := by
  simp [fields]

@[simp] theorem fields_length (w : ℕ) (xs : List ℕ) :
    (fields w xs).length = xs.length * w := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih => simp [fields_cons, ih, Nat.add_mul, Nat.add_comm]

/-- The fixed decoder is followed by one store and the loop increment. -/
def step (a : String) : Com :=
  .seq (.assign "graph.header.len" (.var "fields.width"))
    (.seq SpernerKuhnFixedWidthReadRAM.program
      (.seq (.store a (.var "fields.i") (.var "fixed.decoded"))
        (.assign "fields.i" (.add (.var "fields.i") (.lit 1)))))

def scan (a : String) : Com :=
  .while (.lt (.var "fields.i") (.var "fields.count")) (step a)

def program (a : String) : Com :=
  .seq (.assign "fields.i" (.lit 0)) (scan a)

private theorem set_next_zero («prefix» rest : List ℕ) (v : ℕ) :
    («prefix» ++ List.replicate (rest.length + 1) 0).set «prefix».length v =
      («prefix» ++ [v]) ++ List.replicate rest.length 0 := by
  rw [List.set_append_right «prefix».length v le_rfl]
  simp [List.replicate_succ, List.append_assoc]

/-- Exact suffix contract. The machine never uses a field value as an
array index; malformed coordinate or permutation values are therefore
read just as safely as valid ones. -/
theorem scan_run (a : String) (w B : ℕ) («prefix» xs tail : List ℕ)
    (hwidth : 2 ^ (w + 1) < B)
    (hcount : «prefix».length + xs.length + 2 < B)
    (hvalues : ∀ v ∈ xs, v < 2 ^ w)
    (σ : Env)
    (ha : σ.arrs a = «prefix» ++ List.replicate xs.length 0)
    (hi : σ.vars "fields.i" = «prefix».length)
    (hc : σ.vars "fields.count" = «prefix».length + xs.length)
    (hw : σ.vars "fields.width" = w)
    (hin : σ.inp = bitWords (fields w xs) ++ tail) :
    ∃ τ, Run B (scan a) σ τ ((25 * w + 30) * xs.length + 4) ∧
      τ.arrs a = «prefix» ++ xs ∧
      τ.vars "fields.i" = «prefix».length + xs.length ∧
      τ.vars "fields.count" = «prefix».length + xs.length ∧
      τ.vars "fields.width" = w ∧ τ.inp = tail ∧ τ.out = σ.out ∧
      (∀ b ≠ a, τ.arrs b = σ.arrs b) := by
  induction xs generalizing «prefix» σ with
  | nil =>
      have hcond : (Cond.lt (.var "fields.i") (.var "fields.count")).evalB B σ =
          some false := by
        have hp : «prefix».length < B := by omega
        simpa [hi, hc] using evalB_condLt
          (evalB_var (B := B) (σ := σ) (x := "fields.i") (by simpa [hi] using hp))
          (evalB_var (B := B) (σ := σ) (x := "fields.count") (by simpa [hc] using hp))
      refine ⟨σ, ?_, ?_, ?_, ?_, hw, ?_, rfl, ?_⟩
      · simpa [scan, Cond.size, Expr.size] using
          (Run.while_false (c := step a) hcond)
      · simpa using ha
      · simpa using hi
      · simpa using hc
      · simpa [bitWords] using hin
      · intro b hb; rfl
  | cons v rest ih =>
      have hv : v < 2 ^ w := hvalues v (by simp)
      have hrest : ∀ x ∈ rest, x < 2 ^ w := by
        intro x hx; exact hvalues x (by simp [hx])
      have hwB : w < B := by
        exact (Nat.lt_two_pow_self (n := w)).trans
          ((Nat.pow_le_pow_right (by decide) (by omega : w ≤ w + 1)).trans_lt hwidth)
      have hvB : v < B := hv.trans
        ((Nat.pow_le_pow_right (by decide) (by omega : w ≤ w + 1)).trans_lt hwidth)
      have hiB : «prefix».length < B := by omega
      have hcB : «prefix».length + (v :: rest).length < B := by omega
      have hcond : (Cond.lt (.var "fields.i") (.var "fields.count")).evalB B σ =
          some true := by
        simpa [hi, hc, show «prefix».length < «prefix».length + (v :: rest).length by simp] using
          evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "fields.i") (by simpa [hi] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "fields.count") (by simpa [hc] using hcB))
      let υ := σ.setVar "graph.header.len" w
      have hset : Run B (.assign "graph.header.len" (.var "fields.width")) σ υ 2 := by
        simpa [υ, hw, Expr.size] using
          (Run.assign (x := "graph.header.len")
            (evalB_var (B := B) (σ := σ) (x := "fields.width")
              (by simpa [hw] using hwB)))
      obtain ⟨ρ, hread, hvalue, _, hinρ, houtρ, harrρ⟩ :=
        SpernerKuhnFixedWidthReadRAM.padded_spec v w
          (bitWords (fields w rest) ++ tail) B hv hwidth υ
          ⟨by simp [υ], by simpa [υ, fields_cons, bitWords, List.map_append,
            List.append_assoc] using hin⟩
      have hiρ : ρ.vars "fields.i" = «prefix».length :=
        (hread.frame_var _ (by decide)).trans (by simpa [υ] using hi)
      have haρ : ρ.arrs a = «prefix» ++ List.replicate (rest.length + 1) 0 := by
        simpa [harrρ, υ] using ha
      have hIndexρ : (Expr.var "fields.i").evalB B ρ = some «prefix».length := by
        simpa only [hiρ] using
          (evalB_var (B := B) (σ := ρ) (x := "fields.i")
            (by simpa only [hiρ] using hiB))
      have hValueρ : (Expr.var "fixed.decoded").evalB B ρ = some v := by
        simpa only [hvalue] using
          (evalB_var (B := B) (σ := ρ) (x := "fixed.decoded")
            (by simpa only [hvalue] using hvB))
      have hIndex : «prefix».length < (ρ.arrs a).length := by
        rw [haρ]
        simp only [List.length_append, List.length_replicate]
        omega
      let θ := ρ.setArr a «prefix».length v
      have hstore : Run B (.store a (.var "fields.i") (.var "fixed.decoded")) ρ θ 3 := by
        simpa only [θ, size_var] using (Run.store (a := a) hIndexρ hValueρ hIndex)
      have hnext : «prefix».length + 1 < B := by omega
      let μ := θ.setVar "fields.i" («prefix».length + 1)
      have hiθ : θ.vars "fields.i" = «prefix».length := hiρ
      have hIndexθ : (Expr.var "fields.i").evalB B θ = some «prefix».length := by
        simpa only [hiθ] using
          (evalB_var (B := B) (σ := θ) (x := "fields.i")
            (by simpa only [hiθ] using hiB))
      have hIncEval : (Expr.add (.var "fields.i") (.lit 1)).evalB B θ =
          some («prefix».length + 1) :=
        evalB_bin (op := .add) hIndexθ
          (evalB_lit (B := B) (σ := θ) (by omega : 1 < B)) hnext
      have hinc : Run B (.assign "fields.i" (.add (.var "fields.i") (.lit 1))) θ μ 4 := by
        simpa only [μ, size_add, size_var, size_lit] using
          (Run.assign (x := "fields.i") hIncEval)
      have hbody : Run B (step a) σ μ (25 * w + 25) := by
        simpa only [step] using
          (hset.seq (hread.seq (hstore.seq hinc))).mono (K' := 25 * w + 25) (by omega)
      have haμ : μ.arrs a = («prefix» ++ [v]) ++ List.replicate rest.length 0 := by
        simpa only [μ, θ, Env.setVar, Env.setArr, if_pos rfl, haρ, ite_true] using
          set_next_zero «prefix» rest v
      have hiμ : μ.vars "fields.i" = («prefix» ++ [v]).length := by simp [μ]
      have hcρ : ρ.vars "fields.count" = «prefix».length + (v :: rest).length := by
        rw [hread.frame_var _ (by decide)]
        simpa [υ, Env.setVar] using hc
      have hwρ : ρ.vars "fields.width" = w := by
        rw [hread.frame_var _ (by decide)]
        simpa [υ, Env.setVar] using hw
      have hcμ : μ.vars "fields.count" = («prefix» ++ [v]).length + rest.length := by
        simpa [μ, θ, Env.setVar, Env.setArr, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] using hcρ
      have hwμ : μ.vars "fields.width" = w := by
        simpa [μ, θ, Env.setVar, Env.setArr] using hwρ
      have hinμ : μ.inp = bitWords (fields w rest) ++ tail := hinρ
      obtain ⟨τ, htail, haτ, hiτ, hcτ, hwτ, hinτ, houtτ, hframeτ⟩ :=
        ih («prefix» ++ [v]) (by simpa [Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hcount) hrest μ haμ hiμ hcμ hwμ hinμ
      have hwhole : Run B (scan a) σ τ
          ((25 * w + 30) * (v :: rest).length + 4) := by
        obtain ⟨kb, hkb, hbody'⟩ := hbody
        obtain ⟨kt, hkt, htail'⟩ := htail
        refine ⟨4 + kb + kt, ?_, .while_true hcond hbody' htail'⟩
        simp only [List.length_cons, Nat.mul_succ]
        omega
      refine ⟨τ, hwhole, ?_, ?_, ?_, hwτ, hinτ, ?_, ?_⟩
      · simpa [List.append_assoc] using haτ
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hiτ
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcτ
      · calc
          τ.out = μ.out := houtτ
          _ = ρ.out := rfl
          _ = υ.out := houtρ
          _ = σ.out := rfl
      · intro b hb
        calc
          τ.arrs b = μ.arrs b := hframeτ b hb
          _ = ρ.arrs b := by simp [μ, θ, Env.setVar, Env.setArr, hb]
          _ = υ.arrs b := congrFun harrρ b
          _ = σ.arrs b := rfl

/-- The complete counted reader, from a zero-filled natural array. -/
theorem program_spec (a : String) (w B : ℕ) (xs tail : List ℕ)
    (hwidth : 2 ^ (w + 1) < B) (hcount : xs.length + 2 < B)
    (hvalues : ∀ v ∈ xs, v < 2 ^ w) :
    Spec B (fun σ => σ.arrs a = List.replicate xs.length 0 ∧
      σ.vars "fields.count" = xs.length ∧ σ.vars "fields.width" = w ∧
      σ.inp = bitWords (fields w xs) ++ tail)
      (program a)
      (fun σ τ => τ.arrs a = xs ∧ τ.vars "fields.i" = xs.length ∧
        τ.vars "fields.count" = xs.length ∧ τ.vars "fields.width" = w ∧
        τ.inp = tail ∧ τ.out = σ.out ∧ (∀ b ≠ a, τ.arrs b = σ.arrs b))
      ((25 * w + 30) * xs.length + 6) := by
  intro σ ⟨ha, hc, hw, hin⟩
  let υ := σ.setVar "fields.i" 0
  have hinit : Run B (.assign "fields.i" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign (evalB_lit (B := B) (σ := σ) (by omega : 0 < B))
  obtain ⟨τ, hr, haτ, hiτ, hcτ, hwτ, hinτ, houtτ, hframe⟩ :=
    scan_run a w B [] xs tail hwidth (by simpa using hcount) hvalues υ
      (by simpa [υ] using ha) (by simp [υ])
      (by simpa [υ] using hc) (by simpa [υ] using hw) (by simpa [υ] using hin)
  refine ⟨τ, ?_, by simpa using haτ, by simpa using hiτ,
    by simpa using hcτ, hwτ, hinτ, ?_, ?_⟩
  · simpa only [program] using
      (hinit.seq hr).mono (K' := (25 * w + 30) * xs.length + 6) (by omega)
  · rw [houtτ]; rfl
  · intro b hb; simpa [υ] using hframe b hb

end FairDivision.FE.SpernerKuhnFieldArrayReadRAM
