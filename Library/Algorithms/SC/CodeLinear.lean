import Algorithms.SC.Codes

/-! Encoding by the rows in a multiplicative pair. -/
noncomputable section
namespace SantaClaus.CodePair

variable (p : CodePair)

def encodeLinear : Symbols p.k →ₗ[CodeField] Symbols p.r :=
  Fintype.linearCombination CodeField p.left

theorem encodeLinear_apply (a : Symbols p.k) (t : Fin p.r) :
    p.encodeLinear a t = ∑ i, a i * p.left i t := by
  simp only [encodeLinear, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

theorem encode_mem (a : Symbols p.k) : p.encodeLinear a ∈ p.C := by
  rw [C, ← Fintype.range_linearCombination]
  exact ⟨a,rfl⟩

def encodeC (a : Symbols p.k) : p.C := ⟨p.encodeLinear a,p.encode_mem a⟩

theorem encode_injective (hp : p.Good) : Function.Injective p.encodeLinear := by
  intro a b h
  have he : p.encodeLinear (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [encodeLinear, Fintype.linearCombination_apply] at he
  exact sub_eq_zero.mp (funext ((Fintype.linearIndependent_iff.mp hp.1) _ he))

theorem encode_bijective (hp : p.Good) : Function.Bijective p.encodeC := by
  refine ⟨fun _ _ h => p.encode_injective hp (congrArg Subtype.val h), ?_⟩
  intro u
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun CodeField).mp
    (show u.val ∈ Submodule.span CodeField (Set.range p.left) from u.property)
  refine ⟨a,Subtype.ext ?_⟩
  change p.encodeLinear a = u.val
  rw [encodeLinear, Fintype.linearCombination_apply]
  exact ha

theorem rankBounds (hp : p.Good) : p.k ≤ p.r ∧ p.l ≤ p.r := by
  constructor
  · simpa only [Symbols,Module.finrank_pi,Fintype.card_fin] using hp.1.fintype_card_le_finrank
  · simpa only [Symbols,Module.finrank_pi,Fintype.card_fin] using hp.2.1.fintype_card_le_finrank

end SantaClaus.CodePair
