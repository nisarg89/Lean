import EF1FPO.StronglyPolynomial.TightPathsRAM

/-! Exact native transition of an eligible roster entry. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM

open OAI.Optimization.LinearProgramming RAM Block.Eval

/-- The source is unmarked and the target was discovered in an earlier epoch. -/
structure Eligible (a : ℕ) (m : Mem) : Prop where
  zero : m.index a = 0
  unmarked : m.index (m.index (a+9)) = 0
  reached : 0 < m.index (m.index (a+10))
  earlier : m.index (m.index (a+10)) < m.index (a+5)
  sourceHigh : a+26 < m.index (a+9)
  targetHigh : a+26 < m.index (a+10)

/-- The native rank-gated probe records an eligible edge exactly when its
signed integer equality holds. All costs and coordinates are read on input,
with the two read-after-write scalar hazards explicitly excluded. -/
theorem probe_eligible (s a B W : ℕ) (m : Mem) (x y c : ℤ)
    (hs : Safe W m) (hw : width B ≤ W) (h : Eligible a m)
    (hx : m.data (m.index (a+11)) = x) (hy : m.data (m.index (a+12)) = y)
    (hc : m.data (m.index (a+13)) = c) (hd : m.index (a+12) ≠ s+1)
    (he : m.index (a+13) ≠ s+1 ∧ m.index (a+13) ≠ s+2)
    (hb : y.natAbs ≤ 2^B ∧ c.natAbs ≤ 2^B) :
    ∃ t k, k ≤ 18 ∧ Eval W (probe s a) m k t ∧
      (if x = y+c then
        t.index (m.index (a+9)) = m.index (a+5) ∧
        t.index (m.index (a+9)+1) = m.index (a+10) ∧
        t.index (m.index (a+9)+2) = m.index (a+14)
       else t.index (m.index (a+9)) = 0) := by
  let u := m.putIndex (a+15) (m.index (m.index (a+9)))
  let v := u.putIndex (a+16) (m.index (m.index (a+10)))
  have hu (j : ℕ) (hj : j ≠ a+15) : u.index j = m.index j :=
    Memory.putIndex_ne _ hj _
  have keep (j : ℕ) (h₁ : j ≠ a+15) (h₂ : j ≠ a+16) : v.index j = m.index j :=
    (Memory.putIndex_ne _ h₂ _).trans (hu j h₁)
  have static (j : ℕ) (hj : j < 15) : v.index (a+j) = m.index (a+j) :=
    keep _ (by omega) (by omega)
  have hu15 : u.index (a+15) = 0 := by simp [u,h.unmarked]
  have hv16 : v.index (a+16) = m.index (m.index (a+10)) := by simp [v]
  have noSrc : (Cond.addrLT a (a+15)).test u = false := by
    simp [Cond.test, hu15, hu a (by omega), h.zero]
  have yesDst : (Cond.addrLT a (a+16)).test v = true := by
    have hz : v.index a = 0 := (keep _ (by omega) (by omega)).trans h.zero
    simp [Cond.test,hz,hv16,h.reached]
  have yesOld : (Cond.addrLT (a+16) (a+5)).test v = true := by
    simp [Cond.test,hv16,static 5 (by decide),h.earlier]
  have e₁ : Eval W (.op (.addrLoad (a+15) (a+9))) m 1 u := op_addrLoad m _ _ hs hs
  have vload : u.index (u.index (a+10)) = m.index (m.index (a+10)) := by
    have hhi := h.targetHigh
    rw [hu (a+10) (by omega), hu (m.index (a+10)) (by omega)]
  have e₂ : Eval W (.op (.addrLoad (a+16) (a+10))) u 1 v := by
    simpa only [vload,v] using op_addrLoad (safe := Safe W) u (a+16) (a+10) hs hs
  obtain ⟨w,ew,hwI,wx,wy,_⟩ := arithmetic_correct s a B W v x y c hs hw
    (by change m.data (v.index (a+11)) = _; rwa [static 11 (by decide)])
    (by change m.data (v.index (a+12)) = _; rwa [static 12 (by decide)])
    (by change m.data (v.index (a+13)) = _; rwa [static 13 (by decide)])
    (by simpa only [static 12 (by decide)] using hd)
    (by simpa only [static 13 (by decide)] using he) hb
  have ready : a+26 < w.index (a+9) := by rw [hwI,static 9 (by decide)]; exact h.sourceHigh
  obtain ⟨t,k,hk,et,_,ht⟩ := compareCommit_correct s a W w ew.safe_end ready
  have hc' : w.data (s+1) = w.data (s+2) ↔ x = y+c := by
    rw [wx,wy]
    norm_cast
  let cost := 1 + (1 + (1 + (1 + (1 + (4+k) + 1) + 1)))
  have ev : Eval W (probe s a) m cost t := by
    unfold probe
    exact e₁.seq (.branchFalse noSrc (e₂.seq (.branchTrue yesDst
      (.branchTrue yesOld (ew.seq et)))))
  refine ⟨t,cost,by dsimp [cost]; omega,ev,?_⟩
  by_cases hh : x = y+c
  · simpa [hh,hc',hwI,static 9 (by decide),static 5 (by decide),
      static 10 (by decide),static 14 (by decide)] using ht
  · have eq : t = w := by simpa [hc',hh] using ht
    simp only [hh,ite_false,eq,hwI]
    rw [keep _ (by have hhi := h.sourceHigh; omega) (by have hhi := h.sourceHigh; omega)]
    exact h.unmarked

end EF1FPO.V5TightPathsRAM
