import SantaClaus.Algorithm.RouteWords

/-! Polynomial-time first-index queries on the finite edge and step tables. -/
noncomputable section
namespace SantaClaus.ExchangeTree.Writer
open Complexity FairDivision.Optimization UniformLaxProgramFP
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {n m : α → ℕ} {p : α → Prop}

theorem N.first (hn : N e n) (q : ∀ a, Fin (n a) → Prop)
    (hq : P (ask e n) fun u => q u.1 u.2) (k : ∀ a, Fin (n a))
    (hk : ∀ a, q a (k a)) (hmin : ∀ a j, q a j → (k a).val ≤ j.val) :
    N e fun a => (k a).val := by
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨v,hv,ev⟩ := hq
  refine ⟨_,hu.find hv,?_⟩
  intro a
  simp only [eu]
  apply (List.findIdx_eq (by simp)).mpr
  constructor
  · simp only [List.getElem_range,decide_eq_true_eq]
    exact (ev ⟨a,k a⟩).mpr (hk a)
  · intro j hj
    simp only [List.getElem_range,decide_eq_false_iff_not]
    intro h
    let i : Fin (n a) := ⟨j,hj.trans (k a).isLt⟩
    exact hj.not_ge (hmin a i ((ev ⟨a,i⟩).mp h))

theorem P.selectNat [DecidablePred p] (hp : P e p) (hn : N e n) (hm : N e m) :
    N e fun a => if p a then n a else m a := by
  obtain ⟨u,hu,eu⟩ := hp
  obtain ⟨v,hv,ev⟩ := hn
  obtain ⟨w,hw,ew⟩ := hm
  refine ⟨_,UnaryFn.ite hu hv hw,?_⟩
  intro a
  simp only [eu,ev,ew]

end SantaClaus.ExchangeTree.Writer
