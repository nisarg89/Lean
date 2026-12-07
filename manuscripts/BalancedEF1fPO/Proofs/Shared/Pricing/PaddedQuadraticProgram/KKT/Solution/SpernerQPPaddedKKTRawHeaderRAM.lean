import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadHeaderRAM
import Lax109476Proofs.RamInput

/-!
# Total four-word FE header on arbitrary physical input

The fixed reader always terminates, even if fewer than four header words are
present.  Missing fields are the imported `safeRead` placeholder zero, and
`input.valid` records a short header.  This is the first totality layer for
the ordinary raw-word FE preprocessor and framed parser.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput

def headerValid (xs : List ℕ) : ℕ :=
  if xs.length < 4 then 0 else 1

theorem readHeader_raw_spec (B : ℕ) (xs : List ℕ)
    (hB : 1 < B) :
    Spec B
      (fun σ => σ.inp = xs.length :: xs ∧ σ.InpBounded B)
      SpernerQPPaddedKKTReadHeaderRAM.readHeader
      (fun _ τ =>
        τ.vars "fe.n" = xs.headD 0 ∧
        τ.vars "fe.m" = xs.tail.headD 0 ∧
        τ.vars "fe.D" = xs.tail.tail.headD 0 ∧
        τ.vars "fe.C" = xs.tail.tail.tail.headD 0 ∧
        τ.inp = xs.drop 4 ∧
        τ.vars "input.remaining" = (xs.drop 4).length ∧
        τ.vars "input.valid" = headerValid xs ∧
        τ.InpBounded B)
      39 := by
  rintro σ ⟨hin, hbound⟩
  obtain ⟨τ₀, hr₀, hin₀, hrem₀, hvalid₀, hbound₀, hlen⟩ :=
    startInput_spec B xs hB σ ⟨hin, hbound⟩
  obtain ⟨τ₁, hr₁, hn₁, hin₁, hrem₁, hvalid₁⟩ :=
    safeRead_spec B "fe.n" xs 1 hB hlen (by decide)
      (by decide) (by decide) τ₀
      ⟨hin₀, hrem₀, hvalid₀, hbound₀⟩
  have hlen₁ : xs.tail.length < B := by
    simp only [List.length_tail]
    omega
  have hv₁ : (if xs = [] then 0 else 1) ≤ 1 := by
    split_ifs <;> omega
  obtain ⟨τ₂, hr₂, hm₂, hin₂, hrem₂, hvalid₂⟩ :=
    safeRead_spec B "fe.m" xs.tail
      (if xs = [] then 0 else 1) hB hlen₁ hv₁
      (by decide) (by decide) τ₁
      ⟨hin₁, by simpa using hrem₁, hvalid₁,
        hr₁.inpBounded hbound₀⟩
  have hlen₂ : xs.tail.tail.length < B := by
    simp only [List.length_tail]
    omega
  have hv₂ : (if xs.tail = [] then 0 else if xs = [] then 0 else 1) ≤ 1 := by
    split_ifs <;> omega
  obtain ⟨τ₃, hr₃, hD₃, hin₃, hrem₃, hvalid₃⟩ :=
    safeRead_spec B "fe.D" xs.tail.tail
      (if xs.tail = [] then 0 else if xs = [] then 0 else 1)
      hB hlen₂ hv₂ (by decide) (by decide) τ₂
      ⟨hin₂, by simpa using hrem₂, hvalid₂,
        hr₂.inpBounded (hr₁.inpBounded hbound₀)⟩
  have hlen₃ : xs.tail.tail.tail.length < B := by
    simp only [List.length_tail]
    omega
  have hv₃ :
      (if xs.tail.tail = [] then 0 else
        if xs.tail = [] then 0 else if xs = [] then 0 else 1) ≤ 1 := by
    split_ifs <;> omega
  obtain ⟨τ₄, hr₄, hC₄, hin₄, hrem₄, hvalid₄⟩ :=
    safeRead_spec B "fe.C" xs.tail.tail.tail
      (if xs.tail.tail = [] then 0 else
        if xs.tail = [] then 0 else if xs = [] then 0 else 1)
      hB hlen₃ hv₃ (by decide) (by decide) τ₃
      ⟨hin₃, by simpa using hrem₃, hvalid₃,
        hr₃.inpBounded
          (hr₂.inpBounded (hr₁.inpBounded hbound₀))⟩
  have hn₄ : τ₄.vars "fe.n" = xs.headD 0 :=
    (hr₄.frame_var "fe.n" (by decide)).trans
      ((hr₃.frame_var "fe.n" (by decide)).trans
        ((hr₂.frame_var "fe.n" (by decide)).trans hn₁))
  have hm₄ : τ₄.vars "fe.m" = xs.tail.headD 0 :=
    (hr₄.frame_var "fe.m" (by decide)).trans
      ((hr₃.frame_var "fe.m" (by decide)).trans hm₂)
  have hD₄ : τ₄.vars "fe.D" = xs.tail.tail.headD 0 :=
    (hr₄.frame_var "fe.D" (by decide)).trans hD₃
  have hin₄' : τ₄.inp = xs.drop 4 := by
    simpa only [← List.drop_one, List.drop_drop] using hin₄
  have hrem₄' : τ₄.vars "input.remaining" = (xs.drop 4).length := by
    simp only [List.length_tail, List.length_drop] at hrem₄ ⊢
    omega
  have hvalid₄' : τ₄.vars "input.valid" = headerValid xs := by
    rw [hvalid₄]
    unfold headerValid
    cases xs with
    | nil => simp
    | cons n xs =>
      cases xs with
      | nil => simp
      | cons m xs =>
        cases xs with
        | nil => simp
        | cons D xs =>
          cases xs with
          | nil => simp
          | cons C xs => simp
  have hbound₄ := hr₄.inpBounded
    (hr₃.inpBounded (hr₂.inpBounded
      (hr₁.inpBounded hbound₀)))
  refine ⟨τ₄, ?_, hn₄, hm₄, hD₄, hC₄,
    hin₄', hrem₄', hvalid₄', hbound₄⟩
  simpa [SpernerQPPaddedKKTReadHeaderRAM.readHeader,
    Nat.add_assoc] using hr₀.seq
      (hr₁.seq (hr₂.seq (hr₃.seq hr₄)))

end FairDivision.FE.SpernerQPPaddedKKTRawHeaderRAM
