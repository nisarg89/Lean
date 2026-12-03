import EF1FPO.StronglyPolynomial.TightPathsRAMCorrectModel
import EF1FPO.StronglyPolynomial.TightPaths

/-! The discovery forest and the canonical synchronous path table record the
same first witness at every reached coordinate. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Correct

structure LinkedNames {n D : ℕ} (f : PointerForest n D)
    (names : Option (Fin n) → List (Fin D)) : Prop where
  describe : ∀ a, match names a with
    | [] => rank f a ≤ 1
    | x :: rest => ∃ (i : Fin n) (k : ℕ) (l : V5Trial.Leaf (Fin n) (Fin D)),
      a = some i ∧ f i = some (k,l) ∧ 1 < k ∧ x = l.cost ∧ rest = names l.target

open V5TightPaths (Table Edge tailAt advance rounds)

private abbrev Leaf (n D : ℕ) := V5Trial.Leaf (Fin n) (Fin D)
private abbrev Path (n D : ℕ) := List (Edge n (Fin D))

private def Agree {n D : ℕ} (f : PointerForest n D) (t : Table n (Fin D)) (epoch : ℕ) : Prop :=
  ∀ i, match f i with
  | none => t.get i = none
  | some (k,l) => 1 < k ∧ k < epoch ∧
    ∃ p, tailAt t l.target = some p ∧ t.get i = some ((i,l)::p)

private def candidateAt {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ) (t : Table n (Fin D))
    (i : Fin n) (e : WireEdge n D) : Option (Leaf n D × Path n D) :=
  let l : Leaf n D := ⟨e.target,e.name⟩
  if e.source = i then (V5TightPaths.candidate c y t i l).map (fun path => (l,path)) else none

private def first {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ) (t : Table n (Fin D))
    (xs : List (WireEdge n D)) (i : Fin n) : Option (Leaf n D × Path n D) :=
  xs.findSome? (candidateAt c y t i)

private theorem scan_first {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ) (t : Table n (Fin D))
    (xs : List (WireEdge n D)) (i : Fin n) :
    (V5TightPaths.scan (V5TightPaths.candidate c y t i) (pureRoster xs i)).1 = (first c y t xs i).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    by_cases src : e.source = i
    · cases hc : V5TightPaths.candidate c y t i ⟨e.target,e.name⟩ <;>
        simp [pureRoster,first,candidateAt,src,hc,V5TightPaths.scan] at ih ⊢ <;> exact ih
    · simpa [pureRoster,first,candidateAt,src] using ih

private theorem advance_first {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ) (t : Table n (Fin D))
    (xs : List (WireEdge n D)) (i : Fin n) :
    (advance (pureRoster xs) c y t i).1 = (t.get i).or ((first c y t xs i).map Prod.snd) := by
  unfold advance
  cases ht : t.get i with
  | none => simpa using scan_first c y t xs i
  | some p => rfl

private theorem selected_tail {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ) (t : Table n (Fin D))
    (xs : List (WireEdge n D)) (i : Fin n) {l : Leaf n D} {p : Path n D}
    (h : first c y t xs i = some (l,p)) : ∃ tail, tailAt t l.target = some tail ∧ p = (i,l)::tail := by
  induction xs with
  | nil => simp [first] at h
  | cons e es ih =>
    cases he : candidateAt c y t i e with
    | none => exact ih (by simpa [first,he] using h)
    | some picked =>
      obtain ⟨l',p'⟩ := picked
      have eq : l' = l ∧ p' = p := by simpa [first,he] using h
      obtain ⟨rfl,rfl⟩ := eq
      by_cases hs : e.source = i
      · simp only [candidateAt, hs, ite_true, V5TightPaths.candidate] at he
        split at he <;> rename_i hit
        · cases eq : tailAt t e.target with
          | none => simp [eq] at he
          | some tail =>
            have hp : (⟨e.target,e.name⟩ : Leaf n D) = l' ∧ (i,⟨e.target,e.name⟩)::tail = p' := by
              simpa [eq] using he
            obtain ⟨rfl,rfl⟩ := hp
            exact ⟨tail,eq,rfl⟩
        · simp at he
      · simp [candidateAt,hs] at he

private theorem cutoff_rank {n D : ℕ} {f old : PointerForest n D} {t : Table n (Fin D)}
    {epoch : ℕ} (hepoch : 2 ≤ epoch) (agree : Agree old t epoch)
    (hf : ∀ i, ∃ o : Option (Leaf n D), f i = (old i).or (o.map (fun l => (epoch,l))))
    (a : Option (Fin n)) : (0 < rank f a ∧ rank f a < epoch) ↔ (tailAt t a).isSome = true := by
  cases a with
  | none => simp [rank,tailAt]; omega
  | some i =>
    obtain ⟨other, fo⟩ := hf i
    have spec := agree i
    cases h : old i with
    | none =>
      simp [h] at fo spec
      rw [tailAt,spec]
      cases other <;> simp [rank,fo]
    | some pair =>
      obtain ⟨k,l⟩ := pair
      simp only [h,Option.some_or] at fo spec
      obtain ⟨hk,hke,p,_,ht⟩ := spec
      simp [rank,fo,tailAt,ht,zero_lt_one.trans hk,hke]

private theorem candidate_test {n D : ℕ} (c : Fin D → ℤ) (y : Fin n → ℤ)
    (t : Table n (Fin D)) (e : WireEdge n D) :
    (candidateAt c y t e.source e).isSome = true ↔
      (tailAt t e.target).isSome = true ∧ y e.source = e.target.elim 0 y + c e.name := by
  have leaf : V5Trial.Leaf.eval c y (⟨e.target,e.name⟩ : Leaf n D) = e.target.elim 0 y + c e.name := by
    cases h : e.target <;> simp [V5Trial.Leaf.eval,h]
  by_cases eq : e.target.elim 0 y + c e.name = y e.source
  · simp [candidateAt,V5TightPaths.candidate,leaf,eq]
  · have sym : y e.source ≠ e.target.elim 0 y + c e.name := Ne.symm eq
    simp [candidateAt,V5TightPaths.candidate,leaf,eq,sym]

private theorem pass_projection {n D : ℕ} (old : PointerForest n D) (t : Table n (Fin D))
    (e : ℕ) (he : 2 ≤ e) (agree : Agree old t e) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (xs : List (WireEdge n D)) (i : Fin n) :
    (xs.foldl (chooseEdge c y e) old) i = (old i).or ((first c y t xs i).map (fun p => (e,p.1))) := by
  induction xs using List.reverseRecOn generalizing i with
  | nil => simp [first]
  | append_singleton ls edge ih =>
    let f := ls.foldl (chooseEdge c y e) old
    have xx (a : Option (Fin n)) := cutoff_rank he agree (f := f)
      (fun j => ⟨(first c y t ls j).map Prod.fst, by simpa [f, Option.map_map, Function.comp_def] using ih j⟩) a
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have cur (j : Fin n) : f j = (old j).or ((first c y t ls j).map (fun p => (e,p.1))) := ih j
    have firstEq : first c y t (ls ++ [edge]) i =
        (first c y t ls i).or (candidateAt c y t i edge) := by simp [first]
    rw [firstEq]
    change (chooseEdge c y e f edge) i = (old i).or
      (((first c y t ls i).or (candidateAt c y t i edge)).map (fun p => (e,p.1)))
    by_cases src : i = edge.source
    · subst i
      let test := y edge.source = edge.target.elim 0 y + c edge.name
      have eligible : (0 < rank f edge.target ∧ rank f edge.target < e ∧ test) ↔
          (candidateAt c y t edge.source edge).isSome = true := by
        rw [← and_assoc]
        exact (and_congr (xx edge.target) Iff.rfl).trans (candidate_test c y t edge).symm
      cases oldEntry : old edge.source with
      | none =>
        cases seen : first c y t ls edge.source with
        | none =>
          have clean : f edge.source = none := by simpa [oldEntry,seen] using cur edge.source
          cases answer : candidateAt c y t edge.source edge with
          | none =>
            have no := (not_congr eligible).2 (by simp [answer])
            have fail : ¬ (rank f (some edge.source) = 0 ∧
              0 < rank f edge.target ∧ rank f edge.target < e ∧ test) := fun h => no h.2
            rw [chooseEdge,ite_eq_right fail,clean]
            simp [oldEntry,seen,answer]
          | some p =>
            have yes := eligible.mpr (by simp [answer])
            have pick : p.1 = ⟨edge.target,edge.name⟩ := by
              simp only [candidateAt,ite_true] at answer
              generalize ht : V5TightPaths.candidate c y t edge.source
                ⟨edge.target,edge.name⟩ = r at answer
              cases r with
              | none => simp at answer
              | some v => exact (congrArg Prod.fst (Option.some.inj answer)).symm
            have hit : rank f (some edge.source) = 0 ∧
                0 < rank f edge.target ∧ rank f edge.target < e ∧ test :=
              ⟨by simp [rank,clean],yes⟩
            rw [chooseEdge,ite_eq_left hit]
            simp [oldEntry,seen,answer,pick]
        | some picked =>
          have resident : f edge.source = some (e,picked.1) := by simpa [oldEntry,seen] using cur edge.source
          have skip : ¬ (rank f (some edge.source) = 0 ∧ 0 < rank f edge.target ∧
              rank f edge.target < e ∧ test) := by
            rintro ⟨zero,_⟩
            simp [rank,resident,show e ≠ 0 by omega] at zero
          rw [chooseEdge,ite_eq_right skip,resident]
          simp [oldEntry,seen]
      | some oldPair =>
        obtain ⟨k,l⟩ := oldPair
        have resident : f edge.source = some (k,l) := by simpa [oldEntry] using cur edge.source
        have hk : 1 < k := by simpa [Agree,oldEntry] using (show
          1 < k ∧ k < e ∧ ∃ p, tailAt t l.target = some p ∧ t.get edge.source = some ((edge.source,l) :: p)
          from by simpa [Agree,oldEntry] using agree edge.source).1
        have skip : ¬ (rank f (some edge.source) = 0 ∧ 0 < rank f edge.target ∧
            rank f edge.target < e ∧ test) := by
          rintro ⟨zero,_⟩
          simp [rank,resident,show k ≠ 0 by omega] at zero
        rw [chooseEdge,ite_eq_right skip,resident]
        simp [oldEntry]
    · have skip : candidateAt c y t i edge = none := by simp [candidateAt,Ne.symm src]
      rw [skip,Option.or_none]
      unfold chooseEdge
      split
      · rw [Function.update_of_ne src]; exact cur i
      · exact cur i

private theorem successor_agree {n D : ℕ} (xs : List (WireEdge n D)) (c : Fin D → ℤ) (y : Fin n → ℤ)
    (k : ℕ) (prev : Agree (forestAfter xs c y k) (rounds (pureRoster xs) c y k).1 (k+2)) :
    Agree (forestAfter xs c y (k+1)) (rounds (pureRoster xs) c y (k+1)).1 (k+3) := by
  let f := forestAfter xs c y k
  let t := (rounds (pureRoster xs) c y k).1
  let u := (rounds (pureRoster xs) c y (k+1)).1
  have atPrev (i : Fin n) := pass_projection f t (k+2) (by omega) prev c y xs i
  have tableEq (i : Fin n) : u.get i = (t.get i).or ((first c y t xs i).map Prod.snd) := by
    simpa [u,rounds,t] using advance_first c y t xs i
  have tailKept (a : Option (Fin n)) (p : Path n D) (hp : tailAt t a = some p) : tailAt u a = some p := by
    cases a with
    | none => exact hp
    | some i => simpa [tailAt,tableEq i,show t.get i = some p from hp]
  intro i
  change (match (xs.foldl (chooseEdge c y (k+2)) f) i with
    | none => u.get i = none
    | some (e,l) => 1<e ∧ e<k+3 ∧ ∃ p, tailAt u l.target = some p ∧ u.get i = some ((i,l)::p))
  rw [atPrev i]
  have h := prev i
  change (match f i with
    | none => t.get i = none
    | some (e,l) => 1<e ∧ e<k+2 ∧ ∃ p, tailAt t l.target = some p ∧ t.get i = some ((i,l)::p)) at h
  cases he : f i with
  | none =>
    rw [he] at h
    cases seen : first c y t xs i with
    | none => simp [he,h,seen,tableEq]
    | some pair =>
      obtain ⟨l,p⟩ := pair
      obtain ⟨tail,hold,eq⟩ := selected_tail c y t xs i seen
      simp only [he, Option.none_or,seen,Option.map_some,tableEq,h]
      exact ⟨by omega,by omega,tail,tailKept _ _ hold,congrArg some eq⟩
  | some pair =>
    obtain ⟨e,l⟩ := pair
    rw [he] at h
    obtain ⟨before,previous,p,tail,atI⟩ := h
    simpa only [he,Option.some_or] using And.intro before (And.intro (by omega : e<k+3)
      (show ∃ p, tailAt u l.target = some p ∧ u.get i = some ((i,l)::p) from
        ⟨p,tailKept _ _ tail,by simp [tableEq,atI]⟩))

theorem links_correct {n D : ℕ} (xs : List (WireEdge n D)) (c : Fin D → ℤ) (y : Fin n → ℤ) :
    LinkedNames (forestAfter xs c y n) (fun a => a.elim [] (V5TightPaths.names (pureRoster xs) c y)) := by
  have agreement (k : ℕ) : Agree (forestAfter xs c y k) (rounds (pureRoster xs) c y k).1 (k+2) := by
    induction k with
    | zero => intro i; simp [forestAfter,rounds]
    | succ k ih => exact successor_agree xs c y k ih
  let f := forestAfter xs c y n
  let t := (rounds (pureRoster xs) c y n).1
  let names (i : Option (Fin n)) : List (Fin D) :=
    ((tailAt t i).getD []).map (fun e => e.2.cost)
  have eq : names = fun a => a.elim [] (V5TightPaths.names (pureRoster xs) c y) := by
    funext a
    cases a <;> rfl
  rw [← eq]
  constructor
  intro a
  cases a with
  | none => exact le_rfl
  | some i =>
    have h : Agree f t (n+2) := agreement n
    have desc := h i
    cases e : f i with
    | none =>
      simp [e] at desc
      have empty : names (some i) = [] := by simp [names,tailAt,desc]
      rw [empty]
      change rank f (some i) ≤ 1
      simp [rank,e]
    | some pair =>
      obtain ⟨k,l⟩ := pair
      rw [e] at desc
      obtain ⟨active,_,p,tail,full⟩ := desc
      simpa [names,tailAt,full] using
        (show ∃ (j : Fin n) (q : ℕ) (g : Leaf n D), some i = some j ∧
          f j = some (q,g) ∧ 1 < q ∧ l.cost = g.cost ∧ (p.map (fun x => x.2.cost)) = names g.target from
          ⟨i,k,l,rfl,e,active,rfl,by simp [names,tail]⟩)

end EF1FPO.V5TightPathsRAM.Correct
