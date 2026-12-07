import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Input.BivaluedDenseSweepRAM

/-! Composition of the four raw input axes as finite physical address scans. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedDenseAxesRAM
open OAI.Optimization.LinearProgramming RAM BivaluedCostQueryRAM

def keep (a i : ℕ) : Prop := i < a ∨ 5 < i

structure Appends (a : ℕ) (s t : Memory ℚ) (word : List ℚ) : Prop where
  cursor : t.index 4 = s.index 4 + word.length
  written : ∀ i (hi : i < word.length), t.data (s.index 4+i) = word[i]
  indices : ∀ i, keep a i → t.index i = s.index i
  data : ∀ i, 12 ≤ i → (i < s.index 4 ∨ s.index 4+word.length ≤ i) → t.data i = s.data i

def wordPrefix (word : ℕ → List ℚ) : ℕ → List ℚ
  | 0 => []
  | j+1 => wordPrefix word j ++ word j

def axis (a : ℕ) (body : Block) : Block := .seq (.op (.addrCopy a 7))
  (.loop (.addrLT a 8) (.seq body (.op (.incr a a))))

theorem Appends.trans {a : ℕ} {s t u : Memory ℚ} {x y : List ℚ}
    (raw : 12 ≤ s.index 4) (first : Appends a s t x) (next : Appends a t u y) :
    Appends a s u (x++y) := by
  refine ⟨by rw [next.cursor,first.cursor,List.length_append];omega,?_,?_,?_⟩
  · intro i hi
    by_cases left : i < x.length
    · rw [List.getElem_append_left left,next.data _ (by omega) (Or.inl (by rw [first.cursor];omega))]
      exact first.written i left
    · have hs : x.length ≤ i := by omega
      have hy : i-x.length < y.length := by rw [List.length_append] at hi;omega
      rw [List.getElem_append_right hs]
      have loc : s.index 4+i = t.index 4+(i-x.length) := by rw [first.cursor];omega
      rw [loc,next.written _ hy]
  · intro i hi
    exact (next.indices i hi).trans (first.indices i hi)
  · intro i hi outside
    rw [List.length_append] at outside
    rw [next.data i hi (by rw [first.cursor];omega)]
    exact first.data i hi (by omega)

theorem run_axis {a n B K : ℕ} {body : Block} (ha : a < 4) (word : ℕ → List ℚ)
    (s : Memory ℚ) (hs : safe B s) (raw : 12 ≤ s.index 4) (size : s.index 8 = s.index 7+n)
    (hbody : ∀ j < n, ∀ t, safe B t → Appends a s t (wordPrefix word j) →
      t.index a = s.index 7+j → ∃ u k, k ≤ K ∧ Block.Eval (safe B) body t k u ∧
        Appends (a+1) t u (word j)) :
    ∃ t k, k ≤ n*(K+3)+2 ∧ Block.Eval (safe B) (axis a body) s k t ∧
      Appends a s t (wordPrefix word n) := by
  let I (j : ℕ) (t : Memory ℚ) := safe B t ∧ Appends a s t (wordPrefix word j) ∧
    t.index a = s.index 7+j
  let z := s.putIndex a (s.index 7)
  have a4 : a ≠ 4 := by omega
  have a7 : a ≠ 7 := by omega
  have a8 : a ≠ 8 := by omega
  have init : I 0 z := by
    refine ⟨hs,⟨?_,?_,?_,?_⟩,by simp [z]⟩
    · simp [z,wordPrefix,Ne.symm a4]
    · simp [wordPrefix]
    · intro i hi
      have ne : i ≠ a := by dsimp [keep] at hi;omega
      simp [z,ne]
    · intro i _ _
      rfl
  have start := Block.Eval.op_addrCopy (safe := safe B) s a 7 hs hs
  have keep8 : keep a 8 := Or.inr (by decide)
  have hb (j : ℕ) (hj : j < n) (t : Memory ℚ) (ht : I j t) :
      (Cond.addrLT a 8).test t = true ∧
      ∃ u k, k ≤ K+1 ∧ Block.Eval (safe B) (.seq body (.op (.incr a a))) t k u ∧ I (j+1) u := by
    obtain ⟨gt,pre,cur⟩ := ht
    refine ⟨by simp [Cond.test,cur,pre.indices 8 keep8,size,hj],?_⟩
    obtain ⟨u,k,hk,run,app⟩ := hbody j hj t gt pre cur
    let v := u.putIndex a (u.index a+1)
    have uv : safe B v := run.safe_end
    have akeep : keep (a+1) a := Or.inl (by omega)
    have ui := app.indices a akeep
    have inc : Block.Eval (safe B) (.op (.incr a a)) u 1 v :=
      Block.Eval.op_incr u a a run.safe_end uv
    have last : Appends a t v (word j) := by
      refine ⟨by simpa [v,Ne.symm a4] using app.cursor,app.written,?_,app.data⟩
      intro i hp
      have keep' : keep (a+1) i := by dsimp [keep] at *;omega
      have ne : i ≠ a := by dsimp [keep] at hp;omega
      simpa [v,ne] using app.indices i keep'
    refine ⟨v,k+1,by omega,run.seq inc,uv,pre.trans raw last,?_⟩
    simp [v,ui,cur,Nat.add_assoc]
  have he (t : Memory ℚ) (ht : I n t) : (Cond.addrLT a 8).test t = false ∧ safe B t := by
    obtain ⟨safe',out,pos⟩ := ht
    exact ⟨by simp [Cond.test,pos,out.indices 8 keep8,size],safe'⟩
  obtain ⟨t,k,hk,run,_,app,_⟩ := Block.Eval.loop_invariant I z n (K+1) init hb he
  have bound : k ≤ n*(K+3)+1 := by simpa [Nat.add_assoc] using hk
  exact ⟨t,1+k,by omega,start.seq run,app⟩
end FairDivision.FE.MixedManna.Interval.BivaluedDenseAxesRAM
