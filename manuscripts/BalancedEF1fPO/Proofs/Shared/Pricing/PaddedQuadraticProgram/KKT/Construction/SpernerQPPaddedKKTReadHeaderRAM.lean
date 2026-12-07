import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Lax109476Proofs.RamInput
import Lax808846Proofs.Tactic

/-!
# Costed four-word FE query header reader

The first machine step for the total padded-KKT preprocessor reads the
physical input length and then `n,m,D,C` with the imported safe-input
primitive. Canonical inputs leave precisely the rational payload and
preserve the valid flag. The same fixed command terminates on short or
malformed tapes because `safeRead` never reads past the physical end.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTReadHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open FairDivision.FE

def readHeader : Com :=
  .seq startInput
    (.seq (safeRead "fe.n")
      (.seq (safeRead "fe.m")
        (.seq (safeRead "fe.D") (safeRead "fe.C"))))

theorem readHeader_prefix_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery) (reply : List ℕ)
    (hB : 1 < B) :
    Spec B
      (fun σ => σ.inp = (q.encode ++ reply).length :: (q.encode ++ reply) ∧
        σ.InpBounded B)
      readHeader
      (fun _ τ =>
        τ.vars "fe.n" = q.n ∧ τ.vars "fe.m" = q.m ∧
        τ.vars "fe.D" = q.D ∧ τ.vars "fe.C" = q.C ∧
        τ.inp = (q.payload ++ reply) ∧
        τ.vars "input.remaining" = (q.payload ++ reply).length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B)
      39 := by
  rintro σ ⟨hin, hbound⟩
  let xs := q.encode ++ reply
  obtain ⟨τ₀, hr₀, h₀inp, h₀rem, h₀valid, h₀bound, hlen⟩ :=
    startInput_spec B xs hB σ ⟨hin, hbound⟩
  obtain ⟨τ₁, hr₁, h₁n, h₁inp, h₁rem, h₁valid⟩ :=
    safeRead_spec B "fe.n" xs 1 hB hlen (by decide)
      (by decide) (by decide) τ₀
      ⟨h₀inp, h₀rem, h₀valid, h₀bound⟩
  have hlen₁ : xs.tail.length < B := by
    simp only [List.length_tail]
    omega
  have hvalid₁ : τ₁.vars "input.valid" = 1 := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using h₁valid
  obtain ⟨τ₂, hr₂, h₂m, h₂inp, h₂rem, h₂valid⟩ :=
    safeRead_spec B "fe.m" xs.tail 1 hB hlen₁ (by decide)
      (by decide) (by decide) τ₁
      ⟨h₁inp, by simpa using h₁rem, hvalid₁,
        hr₁.inpBounded h₀bound⟩
  have hlen₂ : xs.tail.tail.length < B := by
    simp only [List.length_tail]
    omega
  have hvalid₂ : τ₂.vars "input.valid" = 1 := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using h₂valid
  obtain ⟨τ₃, hr₃, h₃D, h₃inp, h₃rem, h₃valid⟩ :=
    safeRead_spec B "fe.D" xs.tail.tail 1 hB hlen₂ (by decide)
      (by decide) (by decide) τ₂
      ⟨h₂inp, by simpa using h₂rem, hvalid₂,
        hr₂.inpBounded (hr₁.inpBounded h₀bound)⟩
  have hlen₃ : xs.tail.tail.tail.length < B := by
    simp only [List.length_tail]
    omega
  have hvalid₃ : τ₃.vars "input.valid" = 1 := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using h₃valid
  obtain ⟨τ₄, hr₄, h₄C, h₄inp, h₄rem, h₄valid⟩ :=
    safeRead_spec B "fe.C" xs.tail.tail.tail 1 hB hlen₃ (by decide)
      (by decide) (by decide) τ₃
      ⟨h₃inp, by simpa using h₃rem, hvalid₃,
        hr₃.inpBounded (hr₂.inpBounded
          (hr₁.inpBounded h₀bound))⟩
  have h₄n : τ₄.vars "fe.n" = q.n := by
    have hframe₁ := hr₂.frame_var "fe.n" (by decide)
    have hframe₂ := hr₃.frame_var "fe.n" (by decide)
    have hframe₃ := hr₄.frame_var "fe.n" (by decide)
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using
      hframe₃.trans (hframe₂.trans (hframe₁.trans h₁n))
  have h₄m : τ₄.vars "fe.m" = q.m := by
    have hframe₁ := hr₃.frame_var "fe.m" (by decide)
    have hframe₂ := hr₄.frame_var "fe.m" (by decide)
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using
      hframe₂.trans (hframe₁.trans h₂m)
  have h₄D : τ₄.vars "fe.D" = q.D := by
    have hframe := hr₄.frame_var "fe.D" (by decide)
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using
      hframe.trans h₃D
  have h₄C' : τ₄.vars "fe.C" = q.C := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using h₄C
  have h₄inp' : τ₄.inp = (q.payload ++ reply) := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using h₄inp
  have h₄rem' : τ₄.vars "input.remaining" = (q.payload ++ reply).length := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode,
      List.length_tail, List.append_assoc] using h₄rem
  have h₄valid' : τ₄.vars "input.valid" = 1 := by
    simpa [xs, SpernerQPPaddedKKTQuery.encode, List.append_assoc] using h₄valid
  have h₄bound := hr₄.inpBounded
    (hr₃.inpBounded (hr₂.inpBounded
      (hr₁.inpBounded h₀bound)))
  refine ⟨τ₄, ?_, h₄n, h₄m, h₄D, h₄C',
    h₄inp', h₄rem', h₄valid', h₄bound⟩
  simpa [readHeader, Nat.add_assoc] using
    hr₀.seq (hr₁.seq (hr₂.seq (hr₃.seq hr₄)))


theorem readHeader_canonical_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hB : 1 < B) :
    Spec B
      (fun σ => σ.inp = q.encode.length :: q.encode ∧
        σ.InpBounded B)
      readHeader
      (fun _ τ =>
        τ.vars "fe.n" = q.n ∧ τ.vars "fe.m" = q.m ∧
        τ.vars "fe.D" = q.D ∧ τ.vars "fe.C" = q.C ∧
        τ.inp = q.payload ∧
        τ.vars "input.remaining" = q.payload.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B)
      39 := by
  simpa using readHeader_prefix_spec B q [] hB

end FairDivision.FE.SpernerQPPaddedKKTReadHeaderRAM
