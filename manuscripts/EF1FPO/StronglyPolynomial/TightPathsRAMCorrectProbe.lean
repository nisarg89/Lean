import EF1FPO.StronglyPolynomial.TightPathsRAMProbe

/-! Refinement of one tight-path probe, including all three cases with no writes. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM.Correct

open OAI.Optimization.LinearProgramming RAM Block.Eval

structure ProbeEffect (s a : ℕ) (m t : Mem) (hit : Prop) : Prop where
  wrote : hit → t.index (m.index (a+9)) = m.index (a+5) ∧
    t.index (m.index (a+9)+1) = m.index (a+10) ∧
    t.index (m.index (a+9)+2) = m.index (a+14)
  keep : ∀ j, j ≠ a+15 → j ≠ a+16 →
    (hit → j ≠ m.index (a+9) ∧ j ≠ m.index (a+9)+1 ∧ j ≠ m.index (a+9)+2) →
    t.index j = m.index j
  data : ∀ j, ¬ (s ≤ j ∧ j ≤ s+3) → t.data j = m.data j
  scalarBase : t.data s = m.data s

private theorem compare_full (s a W : ℕ) (m : Mem) (hs : Safe W m) (h : a+26 < m.index (a+9)) :
    ∃ t k, k ≤ 7 ∧ Eval W (compareCommit s a) m k t ∧ t.data = m.data ∧
      (m.data (s+1) = m.data (s+2) → t.index (m.index (a+9)) = m.index (a+5) ∧
        t.index (m.index (a+9)+1) = m.index (a+10) ∧ t.index (m.index (a+9)+2) = m.index (a+14)) ∧
      ∀ j, j ≠ a+15 → (m.data (s+1) = m.data (s+2) →
        j ≠ m.index (a+9) ∧ j ≠ m.index (a+9)+1 ∧ j ≠ m.index (a+9)+2) → t.index j = m.index j := by
  by_cases h₁ : m.data (s+1) < m.data (s+2)
  · exact ⟨m,2,by decide,.branchTrue (by simp [Cond.test,h₁]) (.skip hs),rfl,
      fun e => (ne_of_lt h₁ e).elim,fun _ _ _ => rfl⟩
  by_cases h₂ : m.data (s+2) < m.data (s+1)
  · exact ⟨m,3,by decide,
      .branchFalse (by simp [Cond.test,h₁]) (.branchTrue (by simp [Cond.test,h₂]) (.skip hs)),rfl,
      fun e => (ne_of_lt h₂ e.symm).elim,fun _ _ _ => rfl⟩
  have eq : m.data (s+1) = m.data (s+2) := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
  obtain ⟨t,he,hd,hr,hp,hn,hk⟩ := commit_correct a W m hs h
  refine ⟨t,7,by decide,.branchFalse (by simp [Cond.test,h₁]) (.branchFalse (by simp [Cond.test,h₂]) he),
    hd,fun _ => ⟨hr,hp,hn⟩,?_⟩
  intro j hj hv
  obtain ⟨h₁,h₂,h₃⟩ := hv eq
  exact hk j hj h₁ h₂ h₃

def probeHit (a : ℕ) (m : Mem) (x y c : ℤ) : Prop :=
  m.index (m.index (a+9)) = 0 ∧ 0 < m.index (m.index (a+10)) ∧
    m.index (m.index (a+10)) < m.index (a+5) ∧ x = y+c

/-- Guaranteed native termination and exact data/index effects of every probe. -/
theorem probe_correct (s a B W : ℕ) (m : Mem) (x y c : ℤ)
    (hs : Safe W m) (hw : width B ≤ W)
    (zero : m.index a = 0) (srcHi : a+26 < m.index (a+9)) (dstHi : a+26 < m.index (a+10))
    (hx : m.data (m.index (a+11)) = x) (hy : m.data (m.index (a+12)) = y)
    (hc : m.data (m.index (a+13)) = c) (hd : m.index (a+12) ≠ s+1)
    (he : m.index (a+13) ≠ s+1 ∧ m.index (a+13) ≠ s+2)
    (small : y.natAbs ≤ 2^B ∧ c.natAbs ≤ 2^B) :
    ∃ t k, k ≤ 18 ∧ Eval W (probe s a) m k t ∧ ProbeEffect s a m t (probeHit a m x y c) := by
  let u := m.putIndex (a+15) (m.index (m.index (a+9)))
  let v := u.putIndex (a+16) (m.index (m.index (a+10)))
  have up (j : ℕ) (hj : j ≠ a+15) : u.index j = m.index j := Memory.putIndex_ne _ hj _
  have keep (j : ℕ) (hj : j ≠ a+15) (hk : j ≠ a+16) : v.index j = m.index j :=
    (Memory.putIndex_ne _ hk _).trans (up j hj)
  have static (j : ℕ) (hj : j < 15) : v.index (a+j) = m.index (a+j) := keep _ (by omega) (by omega)
  have ua : u.index a = 0 := (up a (by omega)).trans zero
  have va : v.index a = 0 := (keep a (by omega) (by omega)).trans zero
  have um : u.index (a+15) = m.index (m.index (a+9)) := by simp [u]
  have vm : v.index (a+16) = m.index (m.index (a+10)) := by simp [v]
  have e₁ : Eval W (.op (.addrLoad (a+15) (a+9))) m 1 u := op_addrLoad m _ _ hs hs
  by_cases hn : m.index (m.index (a+9)) = 0
  · have hf : (Cond.addrLT a (a+15)).test u = false := by simp [Cond.test,ua,um,hn]
    have ld : u.index (u.index (a+10)) = m.index (m.index (a+10)) := by
      rw [up (a+10) (by omega),up (m.index (a+10)) (by omega)]
    have e₂ : Eval W (.op (.addrLoad (a+16) (a+10))) u 1 v := by
      simpa only [ld,v] using op_addrLoad (safe := Safe W) u (a+16) (a+10) hs hs
    by_cases positive : 0 < m.index (m.index (a+10))
    · have hp : (Cond.addrLT a (a+16)).test v = true := by simp [Cond.test,va,vm,positive]
      by_cases older : m.index (m.index (a+10)) < m.index (a+5)
      · have ho : (Cond.addrLT (a+16) (a+5)).test v = true := by
          simp [Cond.test,vm,static 5 (by decide),older]
        obtain ⟨w,ew,hwI,wx,wy,hdat⟩ := arithmetic_correct s a B W v x y c hs hw
          (by change m.data (v.index (a+11)) = _; rwa [static 11 (by decide)])
          (by change m.data (v.index (a+12)) = _; rwa [static 12 (by decide)])
          (by change m.data (v.index (a+13)) = _; rwa [static 13 (by decide)])
          (by simpa only [static 12 (by decide)] using hd)
          (by simpa only [static 13 (by decide)] using he) small
        have high : a+26 < w.index (a+9) := by rwa [hwI,static 9 (by decide)]
        obtain ⟨t,k,kl,et,td,hit,tKeep⟩ := compare_full s a W w ew.safe_end high
        have eq : w.data (s+1) = w.data (s+2) ↔ probeHit a m x y c := by
          rw [wx,wy]
          simp only [probeHit,hn,positive,older,true_and]
          norm_cast
        let cost := 1 + (1 + (1 + (1 + (1 + (4+k) + 1) + 1)))
        have ev : Eval W (probe s a) m cost t := by
          unfold probe
          exact e₁.seq (.branchFalse hf (e₂.seq (.branchTrue hp (.branchTrue ho (ew.seq et)))))
        refine ⟨t,cost,by dsimp [cost]; omega,ev,⟨?_,?_,?_,?_⟩⟩
        · intro h
          simpa [hwI,static 9 (by decide),static 5 (by decide),static 10 (by decide),
            static 14 (by decide)] using hit (eq.mpr h)
        · intro j j₁ j₂ fj
          have hi := tKeep j j₁ (fun e => by
            simpa [hwI,static 9 (by decide)] using fj (eq.mp e))
          rw [hi,hwI,keep j j₁ j₂]
        · intro j hj
          have a₁ : j ≠ s+1 := by intro e; apply hj; omega
          have a₂ : j ≠ s+2 := by intro e; apply hj; omega
          have a₃ : j ≠ s+3 := by intro e; apply hj; omega
          rw [td,hdat j a₁ a₂ a₃]
          rfl
        · rw [td,hdat s (by omega) (by omega) (by omega)]
          rfl
      · have ho : (Cond.addrLT (a+16) (a+5)).test v = false := by
          simp [Cond.test,vm,static 5 (by decide),older]
        have ev : Eval W (probe s a) m 6 v := by
          unfold probe
          exact e₁.seq (.branchFalse hf (e₂.seq (.branchTrue hp (.branchFalse ho (.skip hs)))))
        exact ⟨v,6,by decide,ev,⟨fun hit => (older hit.2.2.1).elim,
          fun j hj hk _ => keep j hj hk,fun _ _ => rfl,rfl⟩⟩
    · have hp : (Cond.addrLT a (a+16)).test v = false := by simp [Cond.test,va,vm,positive]
      have ev : Eval W (probe s a) m 4 v := by
        unfold probe
        exact e₁.seq (.branchFalse hf (e₂.seq (.branchFalse hp (.skip hs))))
      exact ⟨v,4,by decide,ev,⟨fun hit => (positive hit.2.1).elim,
        fun j hj hk _ => keep j hj hk,fun _ _ => rfl,rfl⟩⟩
  · have hp : (Cond.addrLT a (a+15)).test u = true := by
      simp [Cond.test,ua,um,Nat.pos_of_ne_zero hn]
    have ev : Eval W (probe s a) m 3 u := by
      unfold probe
      exact e₁.seq (.branchTrue hp (.skip hs))
    exact ⟨u,3,by decide,ev,⟨fun hit => (hn hit.1).elim,
      fun j hj _ _ => up j hj,fun _ _ => rfl,rfl⟩⟩

end EF1FPO.V5TightPathsRAM.Correct
