import Algorithms.SC.Tower
import Algorithms.SC.TowerMatrices
import Algorithms.SC.TowerSeeds

/-! Connect the finite matrix program to the two one-point evaluation codes. -/
noncomputable section
namespace SantaClaus.Tower
open FunctionField.GarciaStichtenoth

local instance : Fintype CodeField := Fintype.ofFinite _

theorem nonemptySeeds : Nonempty Seeds := by
  classical
  let U := {x : CodeField // x ∉ traceKernel CodeField cardField}
  let e : Fin 16256 ≃ U := Fintype.equivOfCardEq (by
    dsimp [U]
    rw [Fintype.card_fin, Fintype.card_subtype_compl, cardField, card_traceKernel cardField]
    rfl)
  let t (x : CodeField) := x ^ 128 / (x ^ (128-1) + 1)
  have step (x : CodeField) : ∃ f : Fin 128 → CodeField, x ^ 128 + x ≠ 0 →
      Function.Injective f ∧ ∀ i, f i ^ 128 + f i = t x := by
    by_cases hx : x ^ 128 + x = 0
    · exact ⟨fun _ => 0,fun h => False.elim (h hx)⟩
    have hfact : x * (x ^ (128-1) + 1) = x ^ 128 + x := by
      rw [mul_add, mul_one, ← pow_succ']
    have hx' : x ≠ 0 := (mul_ne_zero_iff.mp (hfact.symm ▸ hx)).1
    have ht : t x = x * x^128 / (x^128+x) := by
      rw [← hfact, mul_div_mul_left _ _ hx']
    have hpow : (x ^ 128)^128 = x := by
      rw [← pow_mul, ← sq, ← cardField]
      exact FiniteField.pow_card x
    have he : (t x)^(2^7) = t x := by
      rw [ht, div_pow, mul_pow, add_pow_expChar_pow]
      change x^128 * (x^128)^128 / ((x^128)^128+x^128) = _
      rw [hpow,mul_comm,add_comm]
    have hK : Nat.card CodeField = (2^7)^2 := by
      rw [Nat.card_eq_fintype_card,cardField]
      rfl
    let d : Fin 128 ≃ {b : CodeField // b ^ 128 + b = t x} := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact (TauCeti.FiniteField.natCard_pow_add_self_eq hK he).symm)
    exact ⟨fun i => (d i).val,fun _ =>
      ⟨Subtype.val_injective.comp d.injective,fun i => (d i).property⟩⟩
  choose f hf using step
  exact ⟨⟨fun i => (e i).val, f, Subtype.val_injective.comp e.injective,
    fun i hi => (e i).property ((mem_traceKernel_iff cardField _).mpr hi),
    fun x hx => (hf x hx).1, fun x hx => (hf x hx).2⟩⟩

private theorem rows_eq {n m k : ℕ} (e : Ordering n) (u : Fin k → Symbols (towerLength n))
    (hu : Rows (fun i => (e i).val) m u) :
    LinearIndependent CodeField u ∧ Submodule.span CodeField (Set.range u) = code e m := by
  obtain ⟨c,π,hli,hs⟩ := hu
  refine ⟨hli,hs.trans ?_⟩
  exact kernelImage (n := n) (m := m) cardField
    (e ⟨0, by unfold towerLength; positivity⟩) (fun i => e i) π

theorem computedGood {n : ℕ} {p : CodePair} (hp : Computed n p) : p.Good := by
  obtain ⟨a,k,l,u,v,hi,ha,hu,hv,rfl⟩ := hp
  let t : Fin (towerLength n) → Tuples n := fun i =>
    ⟨a i, (mem_splittingTupleSet_iff CodeField cardField n _).mpr (ha i)⟩
  have ht : Function.Injective t := fun _ _ h => hi (congrArg Subtype.val h)
  obtain ⟨o⟩ := orderingExists n
  let e : Ordering n := Equiv.ofBijective t
    ((Fintype.bijective_iff_injective_and_card t).mpr ⟨ht,Fintype.card_congr o⟩)
  obtain ⟨liU,eqU⟩ := rows_eq (m := towerLength n / 12) e u hu
  obtain ⟨liV,eqV⟩ := rows_eq (m := towerLength n / 4) e v hv
  exact good e u v liU liV eqU eqV

end SantaClaus.Tower
