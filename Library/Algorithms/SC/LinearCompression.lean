import Mathlib

/-! Simultaneous preservation of a finite family of XOR equalities by a
uniform binary linear map. Cardinalities refer to full fixed-width seeds. -/
noncomputable section
namespace SantaClaus.LinearCompression
open scoped Classical

abbrev Vec (n : ℕ) := Fin n → Bool
abbrev Seed (n m : ℕ) := Fin m → Vec n
variable {n m : ℕ}

def hash (r : Seed n m) (x : Vec n) : Vec m := fun i => r i ⬝ᵥ x

def failures (m : ℕ) (z : Vec n) :=
  Finset.univ.filter fun r : Seed n m => z ≠ 0 ∧ hash r z = 0

theorem hash_add (r : Seed n m) (x y : Vec n) : hash r (x+y) = hash r x + hash r y := by
  funext i
  exact dotProduct_add _ _ _

theorem loss (m : ℕ) (z : Vec n) :
    (failures m z).card * 2^m ≤ Fintype.card (Seed n m) := by
  by_cases hz : z = 0
  · simp [failures,hz]
  obtain ⟨j,hj⟩ : ∃ j, z j = true := by
    by_contra! h
    exact hz (funext fun i => Bool.eq_false_iff.mpr (h i))
  let bump (y : Vec m) : Seed n m := fun i => Pi.single j (y i)
  have shifts (r : ↥(failures m z)) (y : Vec m) : hash (r.val + bump y) z = y := by
    have bad := (Finset.mem_filter.mp r.property).2.2
    funext i
    have h₀ : r.val i ⬝ᵥ z = 0 := congrFun bad i
    simp only [hash,Pi.add_apply,bump,add_dotProduct,h₀,single_dotProduct,hj,
      Bool.mul_eq_and,Bool.and_true,zero_add]
  let tag (x : ↥(failures m z) × Vec m) := x.1.val + bump x.2
  have hi : Function.Injective tag := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have he : u = v := (shifts a u).symm.trans
      ((congrArg (fun r => hash r z) h).trans (shifts b v))
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have bound := Fintype.card_le_of_injective tag hi
  simpa only [Fintype.card_prod,Fintype.card_coe,Vec,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] using bound

variable {ι : Type*} [Fintype ι] {f : ι → Vec n} {target : Vec n}

def clean (m : ℕ) (f : ι → Vec n) (u : Vec n) :=
  Finset.univ \ (Finset.univ.biUnion fun i => failures m (f i-u))

-- uses: loss
theorem density (h : Fintype.card ι * 16 ≤ 2^m) :
    Fintype.card (Seed n m)*15 ≤ (clean m f target).card * 16 := by
  let all := (Finset.univ : Finset (Seed n m))
  let bad := (Finset.univ : Finset ι).biUnion fun i => failures m (f i-target)
  let N := Fintype.card (Seed n m)
  have bound : bad.card * 2^m ≤ Fintype.card ι * N := by
    apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
    rw [Finset.sum_mul]
    simpa [N] using Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i _ => loss m (f i-target))
  have frac : bad.card * 16 ≤ N := by
    by_cases hi : Fintype.card ι = 0
    · rw [hi,zero_mul] at bound
      have hz : bad.card = 0 := by
        by_contra hn
        exact (not_lt_of_ge bound) (by positivity)
      rw [hz,zero_mul]
      exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hi)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ h).trans bound
  have hcard : N ≤ (clean m f target).card + bad.card :=
    (Finset.card_univ (α := Seed n m)).symm.le.trans
      (Finset.card_le_card_sdiff_add_card (s := all) (t := bad))
  change N*15 ≤ _
  omega

theorem preserve {r : Seed n m} (h : r ∈ clean m f target) :
    ∀ i, hash r (f i) = hash r target ↔ f i = target := by
  intro i
  refine ⟨fun he => ?_,fun he => by rw [he]⟩
  by_contra hne
  apply (Finset.mem_sdiff.mp h).2
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_ne_zero.mpr hne,?_⟩⟩
  funext j
  exact (dotProduct_sub _ _ _).trans (sub_eq_zero.mpr (congrFun he j))

end SantaClaus.LinearCompression
