import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Generic bounded-word input-tape to array loader

A fixed IMP+ loop reads n natural words from the input tape and stores
them in a preallocated zero array. It preserves all other arrays and
the source length register. This is the concrete serialization layer
for the five selected FE row/column fields; input values themselves
must be below the machine word bound. Claimed cost: `12*n+8`.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Read one word and place it in the current destination cell. -/
def sparseWordInputBody (a : String) : Com :=
  .seq (.read "load.word")
    (.seq (.store a (.var "load.i") (.var "load.word"))
      (.assign "load.i" (.add (.var "load.i") (.lit 1))))

/-- Copy the length from `minor.n`, then read exactly that many words. -/
def sparseReadWordArray (a : String) : Com :=
  .seq (.assign "load.n" (.var "minor.n"))
    (.seq (.assign "load.i" (.lit 0))
      (.while (.lt (.var "load.i") (.var "load.n"))
        (sparseWordInputBody a)))

/-- Exact prefix of input words already loaded, with untouched zero
slots after it and the corresponding tape suffix. -/
def SparseWordInputInvariant
    (a : String) (xs rest : List ℕ) (ρ : Env) : Prop :=
  ρ.arrs a = xs.take (ρ.vars "load.i") ++
      List.replicate (xs.length - ρ.vars "load.i") 0 ∧
  ρ.inp = xs.drop (ρ.vars "load.i") ++ rest ∧
  ρ.vars "load.n" = xs.length ∧
  ρ.vars "load.i" ≤ xs.length

/-- A single read/store/increment extends the exact prefix. -/
theorem sparseWordInputBody_spec
    (B : ℕ) (a : String) (xs rest : List ℕ)
    (hnB : xs.length < B)
    (hwords : ∀ v ∈ xs, v < B) :
    Spec B
      (fun ρ => SparseWordInputInvariant a xs rest ρ ∧
        ρ.vars "load.i" < xs.length)
      (sparseWordInputBody a)
      (fun ρ τ =>
        SparseWordInputInvariant a xs rest τ ∧
        τ.vars "load.i" = ρ.vars "load.i" + 1)
      8 := by
  intro ρ ⟨⟨harr, hinp, hcount, hle⟩, hlt⟩
  let i := ρ.vars "load.i"
  have hi : i < xs.length := hlt
  have hiB : i < B := hi.trans hnB
  have hi1B : i + 1 < B := by omega
  have hwordB : xs[i] < B := hwords xs[i]
    (List.getElem_mem hi)
  have hshape : ρ.inp =
      xs[i] :: (xs.drop (i + 1) ++ rest) := by
    rw [hinp, List.drop_eq_getElem_cons hi]
    rfl
  let υ : Env :=
    {ρ.setVar "load.word" xs[i] with
      inp := xs.drop (i + 1) ++ rest}
  have hrRead : Run B (.read "load.word") ρ υ 1 :=
    Run.read hshape
  have hidxυ : υ.vars "load.i" = i := by
    simp [υ, i]
  have hwordυ : υ.vars "load.word" = xs[i] := by
    simp [υ]
  have hidxEval :
      (Expr.var "load.i").evalB B υ = some i := by
    simpa only [hidxυ] using
      (evalB_var (B := B) (σ := υ) (x := "load.i")
        (by rw [hidxυ]; exact hiB))
  have hwordEval :
      (Expr.var "load.word").evalB B υ = some xs[i] := by
    simpa only [hwordυ] using
      (evalB_var (B := B) (σ := υ) (x := "load.word")
        (by rw [hwordυ]; exact hwordB))
  have harrυ : υ.arrs a = xs.take i ++
      List.replicate (xs.length - i) 0 := by
    simpa [υ, i] using harr
  have hslot : i < (υ.arrs a).length := by
    rw [harrυ, List.length_append, List.length_take,
      List.length_replicate, Nat.min_eq_left (Nat.le_of_lt hi)]
    omega
  let ω := υ.setArr a i xs[i]
  have hrStore : Run B
      (.store a (.var "load.i") (.var "load.word"))
      υ ω 3 := by
    simpa [ω, Expr.size] using
      (Run.store hidxEval hwordEval hslot)
  have hprefixLen : (xs.take i).length = i := by
    simp [List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  have hrest : xs.length - i =
      (xs.length - (i + 1)) + 1 := by omega
  have harrω : ω.arrs a = xs.take (i + 1) ++
      List.replicate (xs.length - (i + 1)) 0 := by
    simp only [ω, Env.setArr, if_pos rfl, ite_true]
    rw [harrυ, hrest, List.replicate_succ]
    rw [List.set_append_right i xs[i] (by rw [hprefixLen])]
    simp only [hprefixLen,Nat.sub_self,List.set_cons_zero]
    rw [List.take_succ_eq_append_getElem hi]
    simp only [List.append_assoc, List.singleton_append]
  have hidxω : ω.vars "load.i" = i := by
    simpa [ω] using hidxυ
  have hidxωEval :
      (Expr.var "load.i").evalB B ω = some i := by
    simpa only [hidxω] using
      (evalB_var (B := B) (σ := ω) (x := "load.i")
        (by rw [hidxω]; exact hiB))
  have honeEval : (Expr.lit 1).evalB B ω = some 1 :=
    evalB_lit (by omega)
  have hnextEval :
      (Expr.add (.var "load.i") (.lit 1)).evalB B ω =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hidxωEval honeEval
        (by simpa only [Bop.apply_add] using hi1B))
  let τ := ω.setVar "load.i" (i + 1)
  have hrInc : Run B
      (.assign "load.i" (.add (.var "load.i") (.lit 1)))
      ω τ 4 := by
    simpa [τ, Expr.size] using (Run.assign (x := "load.i") hnextEval)
  have hcountτ : τ.vars "load.n" = xs.length := by
    simp [τ, ω, υ, hcount]
  have hinpτ : τ.inp = xs.drop (i + 1) ++ rest := by
    simp [τ, ω, υ]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [sparseWordInputBody] using
      (Run.seq hrRead (Run.seq hrStore hrInc))
  · refine ⟨?_, hinpτ, hcountτ, ?_⟩
    · simpa [τ] using harrω
    · simpa [τ, Env.setVar] using (show i + 1 ≤ xs.length by omega)
  · simp [τ, i]

/-- The complete input tape prefix becomes the destination array. -/
theorem sparseReadWordArray_spec
    (B : ℕ) (a : String) (xs rest : List ℕ)
    (hnB : xs.length < B)
    (hwords : ∀ v ∈ xs, v < B) :
    Spec B
      (fun σ =>
        σ.arrs a = List.replicate xs.length 0 ∧
        σ.vars "minor.n" = xs.length ∧
        σ.inp = xs ++ rest)
      (sparseReadWordArray a)
      (fun σ τ =>
        τ.arrs a = xs ∧
        τ.inp = rest ∧
        τ.vars "minor.n" = xs.length ∧
        ∀ b ≠ a, τ.arrs b = σ.arrs b)
      (12 * xs.length + 8) := by
  let I := SparseWordInputInvariant a xs rest
  have hstep := sparseWordInputBody_spec B a xs rest
    hnB hwords
  have hle : ∀ ρ, I ρ → ρ.vars "load.i" ≤ xs.length :=
    fun _ h => h.2.2.2
  have hcount : ∀ ρ, I ρ →
      ρ.vars "load.n" = xs.length :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero "load.i" "load.n"
    I xs.length 8 hnB hle hcount hstep
  intro σ ⟨hzero, hminorN, hinp⟩
  have hminorEval :
      (Expr.var "minor.n").evalB B σ =
        some xs.length := by
    simpa only [hminorN] using
      (evalB_var (B := B) (σ := σ) (x := "minor.n")
        (by rw [hminorN]; exact hnB))
  let υ := σ.setVar "load.n" xs.length
  have hrN : Run B
      (.assign "load.n" (.var "minor.n"))
      σ υ 2 := by
    simpa [υ, Expr.size] using (Run.assign (x := "load.n") hminorEval)
  have hpre : I (υ.setVar "load.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [υ] using hzero
    · simpa [υ] using hinp
    · simp [υ]
    · simp
  obtain ⟨τ, hrLoop, hIτ, hidxτ⟩ := hloop υ hpre
  have hrAll : Run B (sparseReadWordArray a)
      σ τ (12 * xs.length + 8) := by
    have hr := Run.seq hrN hrLoop
    have hcost : 2 + ((8 + 4) * xs.length + 6) =
        12 * xs.length + 8 := by omega
    simpa [sparseReadWordArray, hcost] using hr
  have harrτ : τ.arrs a = xs := by
    have h := hIτ.1
    rw [hidxτ] at h
    simpa using h
  have hinpτ : τ.inp = rest := by
    have h := hIτ.2.1
    rw [hidxτ] at h
    simpa using h
  have hminorτ : τ.vars "minor.n" = xs.length := by
    rw [hrAll.frame_var "minor.n" (by
      simp [sparseReadWordArray, sparseWordInputBody, Com.wvars])]
    exact hminorN
  refine ⟨τ, hrAll, harrτ, hinpτ, hminorτ, ?_⟩
  intro b hb
  exact hrAll.frame_arr b (by
    simp [sparseReadWordArray, sparseWordInputBody,
      Com.warrs, hb])

end FairDivision.FE
