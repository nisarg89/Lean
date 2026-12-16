import SantaClaus.Algorithm.PromiseDP
import SantaClaus.Gap.RankOps

/-! A bit table for the rounded utility dynamic program. -/
noncomputable section
namespace SantaClaus.PromiseTest
open QueryNetwork.Index
open scoped Classical

structure Board where
  agents : ℕ
  goods : ℕ
  b : ℕ
  cap : ℕ
  units : ℕ → ℕ → ℕ

namespace Board

variable (r : Board)

def D := gridWidth r.goods r.b
def rows := min ((r.D+1)^r.agents) r.cap

def code (g j u : ℕ) := assemble r.cap (r.D+1) r.agents fun i =>
  readDigit r.cap (r.D+1) j i - (if u = i+1 then r.units i g else 0)

def target := assemble r.cap (r.D+1) r.agents (fun _ => r.D - max 1 r.goods)

def accept (prev : Word) (g j : ℕ) :=
  ∃ u < r.agents+1, prev[r.code g j u]?.getD false = true

def table : ℕ → Word
  | 0 => (List.range r.rows).map fun j => decide (j = 0)
  | g+1 => (List.range r.rows).map fun j => decide (r.accept (table g) g j)

def result := (r.table r.goods)[r.target]?.getD false

variable (I : Inst) (b : ℕ)

structure Fits : Prop where
  n : r.agents = I.n
  m : r.goods = I.m
  param : r.b = b
  space : (gridWidth I.m b+1)^I.n ≤ r.cap
  rounded : ∀ i : Fin I.n, ∀ g : Fin I.m, r.units i g = roundedUnits (gridWidth I.m b) (I.v i g)

def rank (v : UtilityState I (gridWidth I.m b)) :=
  (func (Equiv.refl _) (Equiv.refl _) v).val

def before (j : ℕ) := Finset.univ.filter (fun g : Fin I.m => g.val < j)

theorem rows_correct (h : r.Fits I b) :
    r.D = gridWidth I.m b ∧ r.rows = (gridWidth I.m b+1)^I.n := by
  simp only [D,rows,h.m,h.param,h.n,min_eq_left h.space,and_self]

theorem code_correct (h : r.Fits I b) (g : Fin I.m) (v : UtilityState I (gridWidth I.m b))
    (x : Option (Fin I.n)) :
    r.code g (rank I b v) (x.elim 0 (fun i => i.val + 1)) =
      rank I b (residualDemand I _ v g x) := by
  rw [code,(rows_correct r I b h).1,h.n]
  apply assemble_exact (Equiv.refl _) h.space
  intro i
  have hi := readDigit_exact (Equiv.refl _) h.space v i
  rw [show readDigit r.cap _ (rank I b v) i = (v i).val from hi,h.rounded i g]
  change _ = (v i).val - roundedUnits _ (if x = some i then I.v i g else 0)
  cases x with
  | none => simp [roundedUnits]
  | some j =>
    by_cases hj : j = i
    · subst j; simp
    · simp [hj,show j.val ≠ i.val from mt Fin.ext hj,roundedUnits]

theorem rank_zero (v : UtilityState I (gridWidth I.m b)) :
    rank I b v = 0 ↔ ∀ i, (v i).val = 0 := by
  unfold rank
  rw [func_rank]
  constructor
  · intro h i
    have hi := Finset.single_le_sum (f := fun j : Fin I.n => (v j).val *
      (gridWidth I.m b+1)^j.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.eq_zero_of_le_zero ((Nat.le_mul_of_pos_right _
      (by positivity : 0 < (gridWidth I.m b+1)^i.val)).trans (hi.trans h.le))
  · intro h
    simp [h]

theorem table_length (g : ℕ) : (r.table g).length = r.rows := by
  cases g <;> simp [table]

theorem table_correct (h : r.Fits I b) (j : ℕ) (hj : j ≤ I.m)
    (v : UtilityState I (gridWidth I.m b)) :
    (r.table j)[rank I b v]?.getD false = true ↔ demandMet I _ (before I j) v := by
  have hx (v : UtilityState I (gridWidth I.m b)) : rank I b v < r.rows := by
    rw [(rows_correct r I b h).2]
    exact (func (Equiv.refl _) (Equiv.refl _) v).isLt
  induction j generalizing v with
  | zero =>
    have hz : before I 0 = ∅ := by simp [before]
    rw [hz,demandMet_start,←rank_zero]
    rw [table]
    simp only [List.getElem?_eq_getElem (by simpa using hx v :
      rank I b v < ((List.range r.rows).map fun i => decide (i = 0)).length),
      List.getElem_map,List.getElem_range,Option.getD_some,decide_eq_true_eq]
  | succ j ih =>
    let g : Fin I.m := ⟨j,hj⟩
    have ha : before I (j+1) = insert g (before I j) := by
      ext a
      simp only [before,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
        Fin.ext_iff,g]
      omega
    have hn : g ∉ before I j := by simp [before,g]
    rw [ha,demandMet_step _ _ _ g hn,table]
    simp only [List.getElem?_eq_getElem (by simpa using hx v :
      rank I b v < ((List.range r.rows).map fun i => decide (r.accept (r.table j) j i)).length),
      List.getElem_map,List.getElem_range,Option.getD_some,decide_eq_true_eq]
    have he (o : Option (Fin I.n)) :
        (r.table j)[r.code j (rank I b v) (o.elim 0 (fun i => i.val+1))]?.getD false = true ↔
        demandMet I _ (before I j) (residualDemand I _ v g o) := by
      change (r.table j)[r.code g (rank I b v) (o.elim 0 (fun i => i.val+1))]?.getD false = true ↔ _
      rw [code_correct r I b h g v o]
      exact ih (by omega) _
    constructor
    · rintro ⟨u,hu,hpos⟩
      rw [h.n] at hu
      cases u with
      | zero => exact ⟨none,(he none).mp hpos⟩
      | succ u => exact ⟨some ⟨u,by omega⟩,(he (some ⟨u,by omega⟩)).mp hpos⟩
    · rintro ⟨o,ho⟩
      refine ⟨_,?_,(he o).mpr ho⟩
      rw [h.n]
      cases o with
      | none => exact Nat.zero_lt_succ _
      | some i => exact Nat.succ_lt_succ i.isLt

theorem result_correct (h : r.Fits I b) :
    r.result = true ↔ demandMet I _ Finset.univ (demandTarget I b) := by
  have ht : r.target = rank I b (demandTarget I b) := by
    rw [target,(rows_correct r I b h).1,h.n,h.m]
    apply assemble_exact (Equiv.refl _) h.space
    intro i
    rfl
  have ha : before I I.m = Finset.univ := by
    ext i
    simp [before]
  rw [result,ht,h.m,table_correct r I b h I.m le_rfl,ha]

end Board
end SantaClaus.PromiseTest
