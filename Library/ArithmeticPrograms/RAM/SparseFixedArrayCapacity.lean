import ArithmeticPrograms.RAM.SparseTermRamKeyEncoding
import Lax808846Proofs.Reasoning

/-!
# IMP+ arrays have fixed lengths

The bounded RAM language can read and overwrite existing array slots,
but it has no allocation or resize instruction. Therefore a selected
minor of varying size cannot change the lengths of the five work
arrays or the raw determinant buffers at runtime. The later FE
producer uses one maximum-size allocation and tracks logical prefixes.
This file isolates the machine-model fact that forces that interface.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Every bounded IMP+ run preserves the physical length of every
array, including an array the program writes. -/
theorem sparseBigStepB_array_length
    {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) :
    ∀ a : String, (τ.arrs a).length = (σ.arrs a).length := by
  intro a
  exact Lax109476Proofs.RamAdvanceState.array_length_of_bigStep h.bigStep a

/-- The same fixed-capacity fact for the public costed `Run` API. -/
theorem sparseRun_array_length
    {B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) (a : String) :
    (τ.arrs a).length = (σ.arrs a).length := by
  obtain ⟨_, _, hr⟩ := h
  exact sparseBigStepB_array_length hr a

/-- Keys and three canonical rational fields occupy only the first
`T` slots of maximum-capacity arrays. A later root scan must use the
logical term count `T`, and no theorem may mistake the unused suffix
for extra determinant terms. -/
def SparseTermsRepresentedPrefix
    {d : ℕ} (keyArray coeffBase : String) (E : ℕ)
    (xs : List (SparseTerm d)) (σ : Env) : Prop :=
  (σ.arrs keyArray).take xs.length = sparseKeyWords E xs ∧
  (σ.arrs (coeffBase ++ ".s")).take xs.length =
    (xs.map Prod.snd).map
      Lax109476Proofs.RamRationalArrays.rationalSign ∧
  (σ.arrs (coeffBase ++ ".n")).take xs.length =
    (xs.map Prod.snd).map (fun q => q.num.natAbs) ∧
  (σ.arrs (coeffBase ++ ".d")).take xs.length =
    (xs.map Prod.snd).map (fun q => q.den)

/-- An exact-length representation is also a logical-prefix
representation. This is the easy direction of the future generic
capacity-lifting theorem. -/
theorem sparseTermsRepresented_prefix_of_exact
    {d : ℕ} (keyArray coeffBase : String) (E : ℕ)
    (xs : List (SparseTerm d)) (σ : Env)
    (h : SparseTermsRepresented keyArray coeffBase E xs σ) :
    SparseTermsRepresentedPrefix keyArray coeffBase E xs σ := by
  rcases h with ⟨hkeys, hs, hn, hd⟩
  simp [SparseTermsRepresentedPrefix, hkeys, hs, hn, hd,
    Lax109476Proofs.RamRationalArrays.Represents]

end FairDivision.FE
