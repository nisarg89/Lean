import EF1FPO.StronglyPolynomial.TightPathsRAMModel

/-! Proofs for the native exact-integer tightness test and bounded runner. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open EF1FPO.V5RamSize
open Block.Eval

private theorem safe_put {W : ℕ} {m : Mem} (h : Safe W m) (i : ℕ) {q : ℚ}
    (hq : ratBits q ≤ W) : Safe W (m.putData i q) := by
  intro j
  by_cases e : j = i
  · subst j; simpa using hq
  · simpa [Memory.putData_ne _ e] using h j

private theorem int_height {z : ℤ} {B : ℕ} (h : z.natAbs ≤ 2^B) : Height B (z : ℚ) :=
  ⟨by simpa using h, by simpa using Nat.one_le_pow B 2 (by decide)⟩

theorem arithmetic_correct (s a B W : ℕ) (m : Mem) (x y c : ℤ)
    (hs : Safe W m) (hw : width B ≤ W)
    (hx : m.data (m.index (a+11)) = x) (hy : m.data (m.index (a+12)) = y)
    (hc : m.data (m.index (a+13)) = c)
    (hd : m.index (a+12) ≠ s+1)
    (he : m.index (a+13) ≠ s+1 ∧ m.index (a+13) ≠ s+2) (hb : y.natAbs ≤ 2^B ∧ c.natAbs ≤ 2^B) :
    ∃ t, Eval W (arithmetic s a) m 4 t ∧ t.index = m.index ∧
      t.data (s+1) = x ∧ t.data (s+2) = ((y+c : ℤ) : ℚ) ∧
      ∀ j, j ≠ s+1 → j ≠ s+2 → j ≠ s+3 → t.data j = m.data j := by
  let u := m.putData (s+1) (x : ℚ)
  let v := u.putData (s+2) (y : ℚ)
  let w := v.putData (s+3) (c : ℚ)
  let t := w.putData (s+2) ((y+c : ℤ) : ℚ)
  have h12 : s+1 ≠ s+2 := by omega
  have h13 : s+1 ≠ s+3 := by omega
  have h23 : s+2 ≠ s+3 := by omega
  have h21 : s+2 ≠ s+1 := Ne.symm h12
  have h31 : s+3 ≠ s+1 := Ne.symm h13
  have h32 : s+3 ≠ s+2 := Ne.symm h23
  have qx : ratBits (x : ℚ) ≤ W := by simpa only [hx] using hs (m.index (a+11))
  have qy : ratBits (y : ℚ) ≤ W := by simpa only [hy] using hs (m.index (a+12))
  have qc : ratBits (c : ℚ) ≤ W := by simpa only [hc] using hs (m.index (a+13))
  have hsum : (y+c).natAbs ≤ 2^(B+1) := by
    rw [pow_succ]
    exact (Int.natAbs_add_le y c).trans (by omega)
  have qt : ratBits ((y+c : ℤ) : ℚ) ≤ W := (int_height hsum).ratBits.trans hw
  have hu : Safe W u := safe_put hs _ qx
  have hv : Safe W v := safe_put hu _ qy
  have hws : Safe W w := safe_put hv _ qc
  have ht : Safe W t := safe_put hws _ qt
  have hyu : u.data (u.index (a+12)) = (y : ℚ) := by
    change u.data (m.index (a+12)) = _
    simpa [u, hd] using hy
  have hcv : v.data (v.index (a+13)) = (c : ℚ) := by
    change v.data (m.index (a+13)) = _
    simpa [v, u, he.1, he.2] using hc
  have load_one (m : Mem) (d addr : ℕ) (q : ℚ) (hs' : Safe W m)
      (hq : m.data (m.index addr) = q) : Eval W (.op (.load d addr)) m 1 (m.putData d q) := by
    simpa only [hq] using op_load m d addr hs' (safe_put hs' d (hs' (m.index addr)))
  have e₁ : Eval W (.op (.load (s+1) (a+11))) m 1 u := load_one m _ _ _ hs hx
  have e₂ : Eval W (.op (.load (s+2) (a+12))) u 1 v := load_one u _ _ _ hu hyu
  have e₃ : Eval W (.op (.load (s+3) (a+13))) v 1 w := load_one v _ _ _ hv hcv
  have hz : w.data (s+2) + w.data (s+3) = ((y+c : ℤ) : ℚ) := by
    simp [w, v, h23, Int.cast_add]
  have e₄ : Eval W (.op (.add (s+2) (s+2) (s+3))) w 1 t := by
    simpa only [hz, t] using op_add w (s+2) (s+2) (s+3) hws (hz.symm ▸ ht)
  refine ⟨t, e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip ht)))), rfl, ?_, ?_, ?_⟩
  · simp [t,w,v,u,h12,h13]
  · simp [t]
  · intro j j1 j2 j3
    simp [t,w,v,u,j1,j2,j3]

theorem commit_correct (a W : ℕ) (m : Mem) (hs : Safe W m)
    (hf : a+26 < m.index (a+9)) :
    ∃ t, Eval W (commit a) m 5 t ∧ t.data = m.data ∧
      t.index (m.index (a+9)) = m.index (a+5) ∧
      t.index (m.index (a+9)+1) = m.index (a+10) ∧
      t.index (m.index (a+9)+2) = m.index (a+14) ∧
      ∀ j, j ≠ a+15 → j ≠ m.index (a+9) → j ≠ m.index (a+9)+1 →
        j ≠ m.index (a+9)+2 → t.index j = m.index j := by
  let r := m.index (a+9)
  let u := m.putIndex r (m.index (a+5))
  let v := u.putIndex (a+15) (r+1)
  let w := v.putIndex (r+1) (m.index (a+10))
  let z := w.putIndex (a+15) (r+2)
  let t := z.putIndex (r+2) (m.index (a+14))
  change a+26 < r at hf
  have h (j k : ℕ) (hj : j ≤ 26) : a+j ≠ r+k := by omega
  have h09 : a+9 ≠ a+15 := by omega
  have h10 : a+10 ≠ a+15 := by omega
  have h14 : a+14 ≠ a+15 := by omega
  have h15 : a+15 ≠ r := h 15 0 (by decide)
  have h15' : a+15 ≠ r+1 := h 15 1 (by decide)
  have h15'' : a+15 ≠ r+2 := h 15 2 (by decide)
  have hr9 : a+9 ≠ r := h 9 0 (by decide)
  have hr10 : a+10 ≠ r := h 10 0 (by decide)
  have hr14 : a+14 ≠ r := h 14 0 (by decide)
  have hs14 : a+14 ≠ r+1 := h 14 1 (by decide)
  have e₁ : Eval W (.op (.addrStore (a+9) (a+5))) m 1 u :=
    op_addrStore m _ _ hs hs
  have e₂ : Eval W (.op (.incr (a+15) (a+9))) u 1 v := by
    have he : u.index (a+9) = r := by simpa [u, hr9, r]
    simpa only [he, v] using op_incr u (a+15) (a+9) hs hs
  have e₃ : Eval W (.op (.addrStore (a+15) (a+10))) v 1 w := by
    have h₁ : v.index (a+15) = r+1 := by simp [v]
    have h₂ : v.index (a+10) = m.index (a+10) := by simp [v,u,h10,hr10]
    simpa only [h₁,h₂,w] using op_addrStore v (a+15) (a+10) hs hs
  have e₄ : Eval W (.op (.incr (a+15) (a+15))) w 1 z := by
    have he : w.index (a+15) = r+1 := by simp [w,v,h15']
    simpa only [he,z,Nat.add_assoc] using op_incr w (a+15) (a+15) hs hs
  have e₅ : Eval W (.op (.addrStore (a+15) (a+14))) z 1 t := by
    have h₁ : z.index (a+15) = r+2 := by simp [z]
    have h₂ : z.index (a+14) = m.index (a+14) := by simp [z,w,v,u,h14,hs14,hr14]
    simpa only [h₁,h₂,t] using op_addrStore z (a+15) (a+14) hs hs
  refine ⟨t, e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (.skip hs))))), rfl, ?_, ?_, ?_, ?_⟩
  · change t.index r = _
    simp [t,z,w,v,u,Ne.symm h15,show r ≠ r+1 by omega,show r ≠ r+2 by omega]
  · change t.index (r+1) = _
    unfold t z
    rw [Memory.putIndex_ne _ (show r+1 ≠ r+2 by omega),
      Memory.putIndex_ne _ (Ne.symm h15')]
    simp [w]
  · change t.index (r+2) = _
    simp [t]
  · intro j h1 h2 h3 h4
    change j ≠ r at h2
    change j ≠ r+1 at h3
    change j ≠ r+2 at h4
    simp [t,z,w,v,u,h1,h2,h3,h4]

/-- The two strict comparisons commit exactly at equality. -/
theorem compareCommit_correct (s a W : ℕ) (m : Mem) (hs : Safe W m)
    (hf : a+26 < m.index (a+9)) :
    ∃ t k, k ≤ 7 ∧ Eval W (compareCommit s a) m k t ∧ t.data = m.data ∧
      (if m.data (s+1) = m.data (s+2) then
        t.index (m.index (a+9)) = m.index (a+5) ∧
        t.index (m.index (a+9)+1) = m.index (a+10) ∧
        t.index (m.index (a+9)+2) = m.index (a+14)
      else t = m) := by
  by_cases h₁ : m.data (s+1) < m.data (s+2)
  · refine ⟨m,2,by decide,?_,rfl,by simp [ne_of_lt h₁]⟩
    exact .branchTrue (by simp [Cond.test,h₁]) (.skip hs)
  by_cases h₂ : m.data (s+2) < m.data (s+1)
  · refine ⟨m,3,by decide,?_,rfl,by simp [(ne_of_lt h₂).symm]⟩
    exact .branchFalse (by simp [Cond.test,h₁]) (.branchTrue (by simp [Cond.test,h₂]) (.skip hs))
  have h : m.data (s+1) = m.data (s+2) := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
  obtain ⟨t, ht, hd, hr, hp, hn, _⟩ := commit_correct a W m hs hf
  refine ⟨t,7,by decide,?_,hd,by simp [h,hr,hp,hn]⟩
  exact .branchFalse (by simp [Cond.test,h₁]) (.branchFalse (by simp [Cond.test,h₂]) ht)

theorem runProgram_clock (p : Program) (fuel : ℕ) (s t : State ℚ) (k : ℕ)
    (h : runProgram p fuel s = some (t,k)) : k ≤ fuel ∧ t.pc = p.length := by
  induction fuel generalizing s t k with
  | zero =>
      by_cases e : s.pc = p.length
      · simp [runProgram, e] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨Nat.le_refl _, e⟩
      · simp [runProgram, e] at h
  | succ f ih =>
      by_cases e : s.pc = p.length
      · simp [runProgram, e] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨Nat.zero_le _, e⟩
      · cases hstep : RAM.step p s with
        | none => simp [runProgram, e, hstep] at h
        | some u =>
            cases hrun : runProgram p f u with
            | none => simp [runProgram, e, hstep, hrun] at h
            | some out =>
                obtain ⟨v,j⟩ := out
                simp [runProgram, e, hstep, hrun] at h
                obtain ⟨rfl,rfl⟩ := h
                exact ⟨Nat.succ_le_succ (ih _ _ _ hrun).1, (ih _ _ _ hrun).2⟩

theorem run_clock (R : Ports) (m t : Mem) (k : ℕ) (h : run R m = some (t,k)) :
    k ≤ clock (m.index 76) (m.index R.edgeCount) := by
  cases e : runProgram ((block R).compile 0) (clock (m.index 76) (m.index R.edgeCount)) (m.atPC 0) with
  | none => simp [run,e] at h
  | some u =>
      obtain ⟨v,j⟩ := u
      simp [run,e] at h
      exact h.2 ▸ (runProgram_clock _ _ _ _ _ e).1

theorem clock_poly (n E : ℕ) : clock n E ≤ RAM.polyBound 103 2 (n+E) := by
  let d := n+E+1
  have h₁ : n ≤ d := by omega
  have h₂ : 7 + (E * 33 + 7) + (15 * n + 22) ≤ 84*d := by omega
  have hd : 1 ≤ d := by omega
  have hh : 19 ≤ 19*d^2 := by simpa using Nat.mul_le_mul_left 19 (Nat.one_le_pow 2 d hd)
  change 19 + n * (7 + (E * 33 + 7) + (15 * n + 22)) ≤ 103*d^2
  calc
    _ ≤ 19 + d * (84*d) := Nat.add_le_add_left (Nat.mul_le_mul h₁ h₂) _
    _ ≤ 19*d^2 + d*(84*d) := Nat.add_le_add_right hh _
    _ = _ := by ring

instance fragment_fixedAccess (R : Ports) : (fragment R).FixedAccess := by
  unfold fragment
  infer_instance

end EF1FPO.V5TightPathsRAM
