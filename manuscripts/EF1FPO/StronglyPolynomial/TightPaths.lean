import EF1FPO.StronglyPolynomial.TightPathsModel
import EF1FPO.StronglyPolynomial.Trial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tight primitive paths from an already recovered greatest trial point. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPaths

open V5Trial
open scoped BigOperators

variable {n : ℕ} {κ α : Type*}

private theorem scan_get {β γ : Type*} {f : β → Option γ} {ls : List β} {v : γ}
    (h : (scan f ls).1 = some v) : ∃ a ∈ ls, f a = some v := by
  induction ls with
  | nil => simp [scan] at h
  | cons a as ih =>
      cases he : f a with
      | none =>
          obtain ⟨b, hb, hv⟩ := ih (by simpa [scan, he] using h)
          exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
      | some w =>
          exact ⟨a, List.mem_cons_self, by simpa [scan, he] using h⟩

private theorem scan_isSome {β γ : Type*} {f : β → Option γ} {ls : List β} {a : β}
    {v : γ} (ha : a ∈ ls) (hv : f a = some v) : (scan f ls).1.isSome = true := by
  induction ls with
  | nil => simp at ha
  | cons b bs ih =>
      cases he : f b with
      | some w => simp [scan, he]
      | none =>
          rcases List.mem_cons.mp ha with rfl | ha
          · rw [hv] at he
            cases he
          · simpa [scan, he] using ih ha

private theorem scan_count {β γ : Type*} (f : β → Option γ) (ls : List β) :
    (scan f ls).2 ≤ ls.length := by
  induction ls with
  | nil => simp [scan]
  | cons a as ih => cases h : f a <;> simp [scan, h, ih]

section Exec

variable [Add α] [DecidableEq α] {R : Roster n κ} {c : κ → α} {y : Fin n → α}

private theorem get_succ (k : ℕ) (i : Fin n) :
    (rounds R c y (k + 1)).1.get i = (advance R c y (rounds R c y k).1 i).1 := by
  change (rounds R c y (k + 1)).1[i.val] = _
  simp [rounds]

private theorem tail_succ (k : ℕ) (a : Option (Fin n)) {p : List (Edge n κ)}
    (h : tailAt (rounds R c y k).1 a = some p) :
    tailAt (rounds R c y (k + 1)).1 a = some p := by
  cases a with
  | none => exact h
  | some i =>
      change (rounds R c y k).1.get i = some p at h
      simp [tailAt, get_succ, advance, h]

private theorem rounds_sound (k : ℕ) (a : Option (Fin n)) (p : List (Edge n κ))
    (h : tailAt (rounds R c y k).1 a = some p) :
    Walk R c y a p none ∧ (p.map Prod.fst).Nodup ∧
      ∀ j ∈ p.map Prod.fst, ∃ q, tailAt (rounds R c y k).1 (some j) = some q := by
  induction k generalizing a p with
  | zero =>
      cases a with
      | none =>
          have : p = [] := by simpa [tailAt] using h.symm
          subst p
          exact ⟨.nil _, by simp, by simp⟩
      | some i =>
          change (_root_.Vector.replicate n (none : Option (List (Edge n κ))))[i.val] = some p at h
          simp at h
  | succ k ih =>
      cases a with
      | none =>
          have : p = [] := by simpa [tailAt] using h.symm
          subst p
          exact ⟨.nil _, by simp, by simp⟩
      | some i =>
          have hs := h
          rw [tailAt, get_succ] at hs
          cases ht : (rounds R c y k).1.get i with
          | some q =>
              have hqp : q = p := by simpa [advance, ht] using hs
              subst q
              obtain ⟨hw, hn, hr⟩ := ih (some i) p ht
              exact ⟨hw, hn, fun j hj => let ⟨q, hq⟩ := hr j hj; ⟨q, tail_succ k _ hq⟩⟩
          | none =>
              obtain ⟨l, hl, hc⟩ := scan_get (by simpa [advance, ht] using hs :
                (scan (candidate c y (rounds R c y k).1 i) (R i)).1 = some p)
              by_cases he : l.eval c y = y i
              · cases hq : tailAt (rounds R c y k).1 l.target with
                | none => simp [candidate, he, hq] at hc
                | some q =>
                    have hp : (i, l) :: q = p := by simpa [candidate, he, hq] using hc
                    subst p
                    obtain ⟨hw, hn, hr⟩ := ih l.target q hq
                    refine ⟨.cons hl he hw, ?_, ?_⟩
                    · simp only [List.map_cons, List.nodup_cons]
                      exact ⟨fun hi => by obtain ⟨r, hh⟩ := hr i hi; simp [tailAt, ht] at hh, hn⟩
                    · intro j hj
                      rcases List.mem_cons.mp hj with rfl | hj
                      · exact ⟨_, h⟩
                      · obtain ⟨r, hh⟩ := hr j hj
                        exact ⟨r, tail_succ k _ hh⟩
              · simp [candidate, he] at hc

private theorem rounds_complete {a : Option (Fin n)} {p : List (Edge n κ)}
    (h : Walk R c y a p none) (k : ℕ) (hk : p.length ≤ k) :
    ∃ q, tailAt (rounds R c y k).1 a = some q := by
  generalize hb : (none : Option (Fin n)) = b at h
  induction h generalizing k with
  | nil i => subst i; exact ⟨[], rfl⟩
  | @cons i l es b hl he hw ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
          have hk' : es.length ≤ k := by simpa using hk
          obtain ⟨q, hq⟩ := ih k hk' hb
          cases ht : (rounds R c y k).1.get i with
          | some r => exact ⟨r, tail_succ k (some i) ht⟩
          | none =>
              have hc : candidate c y (rounds R c y k).1 i l = some ((i,l) :: q) := by
                simp [candidate, he, hq]
              have hs := scan_isSome hl hc
              cases ho : (scan (candidate c y (rounds R c y k).1 i) (R i)).1 with
              | none => simp [ho] at hs
              | some r => exact ⟨r, by simp [tailAt, get_succ, advance, ht, ho]⟩

theorem extract_sound (R : Roster n κ) (c : κ → α) (y : Fin n → α) (i : Fin n)
    (p : List (Edge n κ)) (hp : extract R c y i = some p) :
    Walk R c y (some i) p none ∧ (p.map Prod.fst).Nodup ∧ p.length ≤ n := by
  obtain ⟨hw, hn, _⟩ := rounds_sound (R := R) (c := c) (y := y) n (some i) p hp
  exact ⟨hw, hn, by simpa using hn.length_le_card⟩

theorem names_length (R : Roster n κ) (c : κ → α) (y : Fin n → α) (i : Fin n) :
    (names R c y i).length ≤ n := by
  cases h : extract R c y i with
  | none => simp [names, extract] at h ⊢; simp [h]
  | some p =>
      have hp := (extract_sound R c y i p h).2.2
      simpa [names, show (rounds R c y n).1.get i = some p from h] using hp

theorem rounds_count (R : Roster n κ) (c : κ → α) (y : Fin n → α) (k : ℕ) :
    (rounds R c y k).2 ≤ k * ∑ i : Fin n, (R i).length := by
  induction k with
  | zero => simp [rounds]
  | succ k ih =>
      have h (i : Fin n) : (advance R c y (rounds R c y k).1 i).2 ≤ (R i).length := by
        unfold advance
        split
        · exact Nat.zero_le _
        · exact scan_count _ _
      simp only [rounds, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn] 
      rw [Nat.succ_mul]
      exact Nat.add_le_add ih (Finset.sum_le_sum fun i _ => h i)

/-- Bound for coordinate updates, tested leaves, and name extraction visits.
The counted units are abstract operations, not arithmetic bit operations. -/
theorem extraction_count (R : Roster n κ) (c : κ → α) (y : Fin n → α) :
    n * n + (rounds R c y n).2 + (∑ i : Fin n, (names R c y i).length) ≤
      n * (2 * n + ∑ i : Fin n, (R i).length) := by
  have h : (∑ i : Fin n, (names R c y i).length) ≤ n * n := by
    simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => names_length R c y i))
  calc
    _ ≤ n * n + n * (∑ i : Fin n, (R i).length) + n * n :=
      Nat.add_le_add (Nat.add_le_add_left (rounds_count R c y n) _) h
    _ = _ := by ring

end Exec

private theorem Walk.snoc [Add α] {R : Roster n κ} {c : κ → α} {y : Fin n → α}
    {a b : Option (Fin n)} {i : Fin n} {p : List (Edge n κ)} {l : Leaf (Fin n) κ}
    (h : Walk R c y a p b) (hb : b = some i) (hl : l ∈ R i) (he : l.eval c y = y i) :
    Walk R c y a (p ++ [(i, l)]) l.target := by
  induction h with
  | nil => cases hb; exact .cons hl he (.nil _)
  | cons hmem ht _ ih => exact .cons hmem ht (ih hb)

theorem Walk.sum_names [AddCommMonoid α] {R : Roster n κ} {c : κ → α} {y : Fin n → α}
    {a b : Option (Fin n)} {p : List (Edge n κ)} (h : Walk R c y a p b) :
    (p.map (fun e => c e.2.cost)).sum + b.elim 0 y = a.elim 0 y := by
  induction h with
  | nil => simp
  | @cons i l es b hl he hw ih =>
      simp only [List.map_cons, List.sum_cons, Option.elim_some, add_assoc, ih]
      cases l with
      | mk j cost => cases j <;> simpa [Leaf.eval, add_comm] using he

theorem names_sum_of_extract [AddCommMonoid α] [DecidableEq α]
    (R : Roster n κ) (c : κ → α) (y : Fin n → α) (i : Fin n)
    {p : List (Edge n κ)} (hp : extract R c y i = some p) :
    ((names R c y i).map c).sum = y i := by
  have hget : (rounds R c y n).1.get i = some p := hp
  simpa [names, hget, List.map_map, Function.comp_def] using
    (extract_sound R c y i p hp).1.sum_names

private theorem Covered.select_mem {ls : List (Leaf (Fin n) κ)}
    {e : Expr (Fin n) κ} (h : Covered ls e) {c : κ → ℝ} {y : Fin n → ℝ}
    {l : Leaf (Fin n) κ} (hl : l ∈ e.select c y) : l ∈ ls := by
  induction e with
  | leaf a =>
      have he : l = a := by simpa [Expr.select] using hl
      subst l
      exact h
  | min a b ha hb =>
      rcases List.mem_append.mp hl with hl | hl
      · exact ha h.1 hl
      · exact hb h.2 hl
  | max a b ha hb =>
      by_cases he : b.eval c y ≤ a.eval c y
      · exact ha h.1 (by simpa [Expr.select, he] using hl)
      · exact hb h.2 (by simpa [Expr.select, he] using hl)

private theorem policy_walk {R : Roster n κ} {c : κ → ℝ} {y : Fin n → ℝ}
    (P : Policy (Fin n) κ)
    (hmem : ∀ i l, l ∈ P i → l ∈ R i)
    (hfeas : ∀ i l, l ∈ P i → y i ≤ l.eval c y)
    {a b : Option (Fin n)} (p : P.Path a b) :
    letI := P.quiver
    a.elim 0 y ≤ p.addWeight (P.weight c) + b.elim 0 y ∧
      (a.elim 0 y = p.addWeight (P.weight c) + b.elim 0 y →
        ∃ q, Walk R c y a q b ∧ q.length = p.length) := by
  letI := P.quiver
  induction p with
  | nil => exact ⟨by simp, fun _ => ⟨[], .nil _, rfl⟩⟩
  | @cons b d p e ih =>
      cases b with
      | none => exact PEmpty.elim e
      | some j =>
          simp only [Option.elim_some] at ih
          let l := e.val
          have ht : l.target = d := e.property.2
          have hv : l.eval c y = P.weight c e + d.elim 0 y := by
            change l.eval c y = c l.cost + d.elim 0 y
            rw [← ht]
            cases l with
            | mk target k => cases target <;> simp [Leaf.eval, add_comm]
          have hle := hfeas j l e.property.1
          rw [hv] at hle
          simp only [Quiver.Path.addWeight_cons]
          refine ⟨by linarith [ih.1], fun he => ?_⟩
          obtain ⟨q, hq, hlen⟩ := ih.2 (by linarith [ih.1])
          have hlast : l.eval c y = y j := by rw [hv]; linarith [ih.1]
          refine ⟨q ++ [(j, l)], ht ▸ hq.snoc rfl (hmem j l e.property.1) hlast, ?_⟩
          simp [hlen]

private theorem Walk.of_rat_cast {R : Roster n κ} {c : κ → ℚ} {y : Fin n → ℚ}
    {a b : Option (Fin n)} {p : List (Edge n κ)}
    (h : Walk R (fun e => (c e : ℝ)) (fun i => (y i : ℝ)) a p b) :
    Walk R c y a p b := by
  induction h with
  | nil => exact .nil _
  | @cons i l es b hm he _ ih =>
      refine .cons hm ?_ ih
      cases l with
      | mk target k =>
          cases target <;> simp only [Leaf.eval, Option.elim_none, Option.elim_some] at he ⊢ <;>
            exact_mod_cast he

private theorem extract_of_policy (R : Roster n κ) (G : System (Fin n) κ)
    (hR : Covers R G) (c : κ → ℚ) (y : Fin n → ℚ)
    (hy : G.Feasible (fun e => (c e : ℝ)) (fun i => (y i : ℝ))) (i : Fin n)
    (hp : (G.policy (fun e => (c e : ℝ)) (fun i => (y i : ℝ))).IsShortest
      (fun e => (c e : ℝ)) i (y i : ℝ)) : ∃ p, extract R c y i = some p := by
  let r : κ → ℝ := fun e => c e
  let z : Fin n → ℝ := fun j => y j
  obtain ⟨p, _, hlen, heq⟩ := hp.1
  have hmem (j : Fin n) (l : Leaf (Fin n) κ) (hl : l ∈ G.policy r z j) : l ∈ R j :=
    (hR j).select_mem hl
  have hfeas (j : Fin n) (l : Leaf (Fin n) κ) (hl : l ∈ G.policy r z j) :
      z j ≤ l.eval r z := (hy j).trans ((G.expr j).eval_le_selected r z hl)
  obtain ⟨q, hq, hql⟩ := (policy_walk (G.policy r z) hmem hfeas p).2 (by simpa using heq.symm)
  exact rounds_complete hq.of_rat_cast n (hql.trans_le (by simpa using hlen))

/-- At the recovered greatest point, every coordinate has a tight terminal
path within the scan budget. Extra primitive leaves in `R` cause no problem. -/
theorem extract_greatest (R : Roster n κ) (G : System (Fin n) κ) (hR : Covers R G)
    (c : κ → ℚ) (y : Fin n → ℚ) (hy : G.Greatest (fun e => (c e : ℝ)) (fun i => (y i : ℝ)))
    (i : Fin n) : ∃ p, extract R c y i = some p := by
  obtain ⟨z, hz, _, hp⟩ := G.greatest_paths (fun e => (c e : ℝ))
  have heq : z = fun j => (y j : ℝ) := le_antisymm (hy.2 _ hz.1) (hz.2 _ hy.1)
  subst z
  exact extract_of_policy R G hR c y hy.1 i (hp i)

theorem names_sum (R : Roster n κ) (G : System (Fin n) κ) (hR : Covers R G)
    (c : κ → ℚ) (y : Fin n → ℚ) (hy : G.Greatest (fun e => (c e : ℝ)) (fun i => (y i : ℝ)))
    (i : Fin n) : ((names R c y i).map c).sum = y i := by
  obtain ⟨p, hp⟩ := extract_greatest R G hR c y hy i
  exact names_sum_of_extract R c y i hp

/-- The bounded name packet shape used by `V5Exact.CandidateSource`. -/
def packet [Add α] [DecidableEq α] (R : Roster n κ) (c : κ → α) (y : Fin n → α) :
    {p : Fin n → List κ // ∀ i, (p i).length ≤ n} :=
  ⟨names R c y, names_length R c y⟩

/-- The real name sums satisfy the greatestness premise of `recordedTrial_spec`. -/
theorem packet_greatest (R : Roster n κ) (G : System (Fin n) κ) (hR : Covers R G)
    (c : κ → ℚ) (y : Fin n → ℚ) (hy : G.Greatest (fun e => (c e : ℝ)) (fun i => (y i : ℝ))) :
    G.Greatest (fun e => (c e : ℝ))
      (fun i => (((packet R c y).1 i).map (fun e => (c e : ℝ))).sum) := by
  have h : (fun i => (((packet R c y).1 i).map (fun e => (c e : ℝ))).sum) =
      (fun i => (y i : ℝ)) := by
    funext i
    simpa only [packet, Rat.cast_list_sum, List.map_map, Function.comp_def] using
      congrArg (fun r : ℚ => (r : ℝ)) (names_sum R G hR c y hy i)
  rw [h]
  exact hy

end EF1FPO.V5TightPaths
