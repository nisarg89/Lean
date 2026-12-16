import SantaClaus.Applications.CompressionInput
import SantaClaus.Applications.CompressionMod

/-! Exact binary operations on signed list entries for both the lifted
queries and the final check on the original input. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity ExchangeTree.Writer
open scoped Classical

variable {α : Type} {e x : α → Word} {m : α → ℕ} {z : α → ℤ}

-- uses: read_natural
theorem magnitude (hx : W e x) : Q e fun a => (Nat.fromBitsLE ((x a).drop 1) : ℚ) := by
  apply read_natural
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨_,drop_mem_FP hf (UnaryFn.const 1),?_⟩
  intro a
  rw [he]

-- uses: ExchangeTree.Writer.W.field fieldAt_pack
theorem emit_integer (hz : Q e fun a => (z a : ℚ)) :
    W e fun a => Source.intWord (z a) := by
  have hr : W e (fun a => ratBits (z a)) := hz
  obtain ⟨u,hu,eu⟩ := hr.field (N.const 0)
  obtain ⟨v,hv,ev⟩ := hr.field (N.const 1)
  refine ⟨_,Cobham.appendFn_mem_FP hu hv,?_⟩
  intro a
  simp (disch := simp) [eu,ev,ratBits,fieldAt_pack,Source.intWord]

-- uses:
theorem signed_mod (x : Word) (m : ℕ) :
    let b := Nat.fromBitsLE (x.drop 1) % m
    ((signed x % m : ℤ) : ℚ) =
      if x[0]?.getD false then (if (b:ℚ) ≤ 0 then 0 else (m:ℚ)-b) else b := by
  let n := Nat.fromBitsLE (x.drop 1)
  have eh : ((n % m : ℕ) : ℚ) ≤ 0 ↔ (m:ℤ) ∣ (n:ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero,← Int.natCast_emod]
    norm_cast
    omega
  change (((if x[0]?.getD false then -(n:ℤ) else (n:ℤ)) % m : ℤ) : ℚ) =
    if x[0]?.getD false then (if ((n % m : ℕ):ℚ) ≤ 0 then 0 else (m:ℚ)-(n%m:ℕ))
      else (n%m:ℕ)
  simp only [eh]
  split
  · rw [Int.neg_emod]
    split <;> simp only [← Int.natCast_emod,Int.cast_sub,Int.natAbs_natCast,Int.cast_natCast,Int.cast_zero]
  · rw [← Int.natCast_emod,Int.cast_natCast]

-- uses: magnitude ExchangeTree.Writer.P.choose
theorem read_integer (hx : W e x) : Q e fun a => (signed (x a) : ℚ) := by
  have hm := magnitude hx
  refine (hx.bit.choose ((Q.const 0).sub hm) hm).congr ?_
  intro a
  by_cases h : (x a)[0]?.getD false = true <;> simp [signed,h]

-- uses: read_mod magnitude signed_mod ExchangeTree.Writer.P.choose
theorem residue (hx : W e x) (hm : Q e fun a => (m a : ℚ)) :
    Q e fun a => ((signed (x a) % m a : ℤ) : ℚ) := by
  have h := read_mod (magnitude hx) hm
  have hh := (h.le (Q.const 0)).choose (Q.const 0) (hm.sub h)
  refine (hx.bit.choose hh h).congr ?_
  intro a
  exact (signed_mod _ _).symm

-- uses: residue ExchangeTree.Writer.N.rat
theorem read_lift (hx : W e x) (hm : Q e fun a => (m a : ℚ))
    {j : α → ℕ} (hj : N e j) :
    Q e fun a => (lift (signed (x a)) (m a) (j a) : ℚ) := by
  refine ((residue hx hm).add (hj.rat.mul hm)).congr ?_
  intro a
  simp [lift]

end SantaClaus.Compression

