import SantaClaus.Algorithm.BatchProgress
import SantaClaus.Algorithm.RoundLoop

/-! A best support point gives a complete new round state. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Augment RoundLoop

variable {s : ExchangeInput} {a : ExchangeBatch s} {A B : Alloc s.I}
    {t : ℕ} {h : Round s B t} {ho : 1 ≤ opt s.I}

def ExchangeBatch.update (a : ExchangeBatch s) (B A : Alloc s.I) :=
  let P := retainRows (a.smallSet B)ᶜ A
  let Q := retainRows (a.smallSet B) A
  pack [out s.I P,out s.I Q,setBitsSC ((Owners P ∪ Owners Q)ᶜ)]

theorem Pick.step (p : Pick a h ho A) (ht : t < 4 * roundsLog s.I.n) :
    Step s t (a.update B A) := by
  let P := retainRows (a.smallSet B)ᶜ A
  let Q := retainRows (a.smallSet B) A
  refine ⟨P,Q,p.single,p.big,rfl,?_,p.progress ht⟩
  refine ⟨?_,p.low,?_,rfl,?_⟩
  · intro i g hg
    change P g = none
    cases he : P g with
    | none => rfl
    | some j =>
      obtain ⟨hi,hg⟩ := retained.mp hg
      obtain ⟨hj,he⟩ := retained.mp he
      obtain rfl := Option.some.inj (hg.symm.trans he)
      exact (Finset.mem_compl.mp hj hi).elim
  · change Disjoint (Owners P) (Owners Q)
    unfold P Q
    rw [retained_owners,retained_owners]
    exact Finset.disjoint_left.mpr fun i hi hj =>
      Finset.mem_compl.mp (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hj).1
  · intro i hi
    change i ∈ Owners (retainRows (a.smallSet B) A) at hi
    rw [retained_owners] at hi
    have hh := (Finset.mem_inter.mp hi).1
    refine ⟨Nat.succ_pos _,?_⟩
    change roundFloor s.I.n s.h (t+1) ≤ util s.I (retainRows (a.smallSet B) A) i
    rw [retained_util A i hh]
    exact p.small i hh

end SantaClaus
