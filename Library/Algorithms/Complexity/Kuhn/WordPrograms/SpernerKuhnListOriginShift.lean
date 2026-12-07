import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnListEOLRecovery

/-!
# Move FE's one-hot external source to GameTheory's zero origin

FE's canonical source has its first bit set. GameTheory's succinct EOL format
uses the all-zero word as origin. Flipping the first bit is a length-preserving
involution; conjugating both semantic pointers transports source, edges, and
raw pointer mismatches without changing the underlying graph. The FP cost of
this simple list operation is a separate computational adapter.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Toggle the source-flag bit and leave the remaining word unchanged. -/
def kuhnFlipSourceBit : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

@[simp] theorem kuhnFlipSourceBit_flip (l : List Bool) :
    kuhnFlipSourceBit (kuhnFlipSourceBit l) = l := by
  cases l with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem kuhnFlipSourceBit_injective : Function.Injective kuhnFlipSourceBit := by
  intro l k h
  have hf := congrArg kuhnFlipSourceBit h
  simpa using hf

@[simp] theorem kuhnFlipSourceBit_length (l : List Bool) :
    (kuhnFlipSourceBit l).length = l.length := by
  cases l <;> simp [kuhnFlipSourceBit]

/-- The canonical FE source is one true bit followed by false bits. -/
theorem kuhnRecursiveSourceList_eq (n q : ℕ) :
    kuhnRecursiveStateToList (none : KuhnRecursiveState n q) =
      true :: List.replicate
        (Nat.size n + ((n + 1) * Nat.size q + n * Nat.size n)) false := by
  change List.ofFn
    (Fin.append
      (Fin.append (fun _ : Fin 1 => true)
        (fun _ : Fin (Nat.size n) => false))
      (fun _ : Fin ((n + 1) * Nat.size q + n * Nat.size n) => false)) = _
  simp [List.ofFn_fin_append, List.ofFn_const]

/-- Toggling the FE source flag gives GameTheory's all-zero origin at the
same exact width. -/
theorem kuhnFlipSourceBit_source (n q : ℕ) :
    kuhnFlipSourceBit
        (kuhnRecursiveStateToList (none : KuhnRecursiveState n q)) =
      List.replicate (kuhnNestedWordBits n q) false := by
  rw [kuhnRecursiveSourceList_eq]
  simp only [kuhnFlipSourceBit, Bool.not_true, kuhnNestedWordBits]
  have hlen :
      1 + Nat.size n + ((n + 1) * Nat.size q + n * Nat.size n) =
        (Nat.size n + ((n + 1) * Nat.size q + n * Nat.size n)) + 1 := by
    omega
  rw [hlen, List.replicate_succ]

/-- Conjugate any Boolean-list pointer by the source-bit involution. -/
def kuhnConjugateSourceBit (f : List Bool → List Bool)
    (l : List Bool) : List Bool :=
  kuhnFlipSourceBit (f (kuhnFlipSourceBit l))

/-- Conjugation preserves length preservation. -/
theorem kuhnConjugateSourceBit_length (f : List Bool → List Bool)
    (hf : ∀ l, (f l).length = l.length) (l : List Bool) :
    (kuhnConjugateSourceBit f l).length = l.length := by
  simp [kuhnConjugateSourceBit, hf]

/-- The source shift commutes with function composition after undoing the
intermediate flip. -/
theorem kuhnConjugateSourceBit_comp (f g : List Bool → List Bool)
    (l : List Bool) :
    kuhnConjugateSourceBit f (kuhnConjugateSourceBit g l) =
      kuhnFlipSourceBit (f (g (kuhnFlipSourceBit l))) := by
  simp [kuhnConjugateSourceBit]

/-- Conjugation transports a raw outgoing pointer mismatch exactly. -/
theorem kuhnConjugateSourceBit_outgoing_mismatch
    (P S : List Bool → List Bool) (l : List Bool) :
    kuhnConjugateSourceBit P (kuhnConjugateSourceBit S l) ≠ l ↔
      P (S (kuhnFlipSourceBit l)) ≠ kuhnFlipSourceBit l := by
  constructor
  · intro hm heq
    apply hm
    rw [kuhnConjugateSourceBit_comp, heq]
    exact kuhnFlipSourceBit_flip l
  · intro hm heq
    apply hm
    have hf := congrArg kuhnFlipSourceBit heq
    simpa [kuhnConjugateSourceBit_comp] using hf

/-- Conjugation transports the incoming raw pointer mismatch. -/
theorem kuhnConjugateSourceBit_incoming_mismatch
    (P S : List Bool → List Bool) (l : List Bool) :
    kuhnConjugateSourceBit S (kuhnConjugateSourceBit P l) ≠ l ↔
      S (P (kuhnFlipSourceBit l)) ≠ kuhnFlipSourceBit l :=
  kuhnConjugateSourceBit_outgoing_mismatch S P l

/-- Both raw End-of-Line mismatch clauses are invariant under the source-bit
conjugation, after applying the flip to the candidate word. -/
theorem kuhnConjugateSourceBit_raw_mismatch
    (P S : List Bool → List Bool) (l : List Bool) :
    (kuhnConjugateSourceBit P (kuhnConjugateSourceBit S l) ≠ l ∨
      kuhnConjugateSourceBit S (kuhnConjugateSourceBit P l) ≠ l) ↔
    (P (S (kuhnFlipSourceBit l)) ≠ kuhnFlipSourceBit l ∨
      S (P (kuhnFlipSourceBit l)) ≠ kuhnFlipSourceBit l) := by
  rw [kuhnConjugateSourceBit_outgoing_mismatch,
    kuhnConjugateSourceBit_incoming_mismatch]

/-- FE's exact edge becomes an edge of the source-shifted list pointers. -/
theorem KuhnNestedColoring.conjugatedSuccessor_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    kuhnConjugateSourceBit C.successorListSpec
        (kuhnFlipSourceBit (kuhnRecursiveStateToList s)) =
      kuhnFlipSourceBit (kuhnRecursiveStateToList t) := by
  simp [kuhnConjugateSourceBit, C.successorListSpec_of_edge s t h]

/-- FE's incoming edge becomes an edge of the source-shifted list pointers. -/
theorem KuhnNestedColoring.conjugatedPredecessor_of_edge {n q : ℕ}
    (C : KuhnNestedColoring n q)
    (s t : KuhnRecursiveState n q) (h : KuhnNestedEdge C s t) :
    kuhnConjugateSourceBit C.predecessorListSpec
        (kuhnFlipSourceBit (kuhnRecursiveStateToList t)) =
      kuhnFlipSourceBit (kuhnRecursiveStateToList s) := by
  simp [kuhnConjugateSourceBit, C.predecessorListSpec_of_edge s t h]

end FairDivision.FE
