import EF1FPO.StronglyPolynomial.EllipsoidRAM
import EF1FPO.StronglyPolynomial.RamSize
import Mathlib.Data.Nat.Sqrt
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5EllipsoidRAM EF1FPO.V5RamSize

namespace EF1FPO.V5EllipsoidSqrt

def sqrtUpper (q : ℚ) (g : ℚ) : ℚ :=
  ((Nat.sqrt (Nat.ceil (q * g ^ 2)) + 1 : ℕ) : ℚ) / g

def width (b e H : ℕ) : ℕ :=
  max (3 + 2*(H+2*e)) (max (3 + 2*(2*b+1)) (3 + 2*(b+e)))

def init (a : ℕ) : Block := Block.straight
  [.const (a+2) 1, .const (a+7) 2, .const (a+3) 0, .copy (a+4) (a+1),
    .mul a a (a+6), .mul a a (a+6)]

def iteration (a : ℕ) : Block :=
  .seq (.op (.div (a+4) (a+4) (a+7)))
    (.seq (.op (.add (a+5) (a+3) (a+4)))
      (.seq (.op (.mul (a+8) (a+5) (a+5)))
        (.seq (.op (.sub (a+8) (a+8) (a+2)))
          (.branch (.scalarLT (a+8) a) (.op (.copy (a+3) (a+5))) .skip))))

def sqrtBlock (a counter limit : ℕ) : Block :=
  .seq (init a) (.seq (.forRange counter limit (iteration a))
    (Block.straight [.add (a+3) (a+3) (a+2), .div (a+3) (a+3) (a+6)]))

def prepared (a counter limit : ℕ) : Block :=
  .seq (pow2 (a+1) counter limit) (sqrtBlock a counter limit)

def fragment (a counter limit : ℕ) : Fragment := .ofBlock (prepared a counter limit)

theorem candidate_iff (x : ℚ) (hx : 0 ≤ x) (v : ℕ) :
    v ≤ Nat.sqrt (Nat.ceil x) ↔ (v : ℚ)^2 - 1 < x := by
  rw [Nat.le_sqrt']
  by_cases hv : v = 0
  · subst v
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.zero_le, Nat.cast_zero, zero_sub,
      true_iff]
    linarith
  · have hs : 0 < v^2 := by positivity
    have hcast : (((v^2-1 : ℕ) : ℚ)) = (v : ℚ)^2-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ v^2), Nat.cast_pow, Nat.cast_one]
    rw [show v^2 ≤ Nat.ceil x ↔ v^2-1 < Nat.ceil x by omega, Nat.lt_ceil, hcast]

open Block.Eval

private theorem safe_put {W a : ℕ} {s : Memory ℚ} {x : ℚ}
    (hs : Safe W s) (hx : ratBits x ≤ W) : Safe W (s.putData a x) := by
  intro i
  change ratBits ((s.putData a x).data i) ≤ W
  by_cases h : i = a
  · simpa [h] using hx
  · rw [Memory.putData_ne _ h]
    exact hs i

private theorem safe_height {L W a : ℕ} {s : Memory ℚ} {x : ℚ}
    (hs : Safe W s) (hx : Height L x) (h : 3 + 2*L ≤ W) : Safe W (s.putData a x) :=
  safe_put hs (hx.ratBits.trans h)

private theorem natHeight {b n : ℕ} (h : n ≤ 2^b) : Height b (n : ℚ) := by
  exact ⟨by simpa using h, by simpa using (Nat.one_le_pow b 2 (by decide))⟩

private theorem powHeight (b : ℕ) : Height b ((2 : ℚ)^b) := by
  simpa using (natHeight (b := b) (n := 2^b) le_rfl)

private def Protected (a i : ℕ) : Prop := i < a ∨ i = a+1 ∨ i = a+6 ∨ a+8 < i

private theorem protected_ne {a i j : ℕ} (hi : Protected a i)
    (hj₁ : a ≤ j) (hj₂ : j ≤ a+8) (h₁ : j ≠ a+1) (h₆ : j ≠ a+6) : i ≠ j := by
  unfold Protected at hi
  omega

private theorem init_correct (a b e H W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hp : m.data (a+1) = (2 : ℚ)^b) (hg : m.data (a+6) = (2 : ℚ)^e)
    (hH : Height H (m.data a)) (hw : width b e H ≤ W) :
    ∃ s, Block.Eval (Safe W) (init a) m 6 s ∧
      s.data a = m.data a * m.data (a+6)^2 ∧ s.data (a+2) = 1 ∧ s.data (a+7) = 2 ∧
      s.data (a+3) = 0 ∧ s.data (a+4) = (2 : ℚ)^b ∧ s.index = m.index ∧
      (∀ i, Protected a i → s.data i = m.data i) := by
  have hscale : 3 + 2*(H+2*e) ≤ W := (le_max_left ..).trans hw
  have hbin : 3 + 2*(2*b+1) ≤ W := (le_max_left ..).trans ((le_max_right ..).trans hw)
  let r := m.data a
  let g := m.data (a+6)
  have hG : Height e g := by
    change Height e (m.data (a+6))
    rw [hg]
    exact powHeight e
  let s₁ := m.putData (a+2) 1
  let s₂ := s₁.putData (a+7) 2
  let s₃ := s₂.putData (a+3) 0
  let s₄ := s₃.putData (a+4) ((2 : ℚ)^b)
  let s₅ := s₄.putData a (r*g)
  let s₆ := s₅.putData a (r*g^2)
  have h₁ : Safe W s₁ := safe_height hm (natHeight (b := 0) (n := 1) (by decide)) (by omega)
  have h₂ : Safe W s₂ := safe_height h₁ (natHeight (b := 1) (n := 2) (by decide)) (by omega)
  have h₃ : Safe W s₃ := safe_height h₂ (natHeight (b := 0) (n := 0) (by decide)) (by omega)
  have h₄ : Safe W s₄ := safe_height h₃ (powHeight b) (by omega)
  have h₅ : Safe W s₅ := safe_height h₄ (hH.mul hG) (by omega)
  have h₆ : Safe W s₆ := safe_height h₅ ((hH.mul hG).mul hG |>.mono (by omega) |> fun h =>
    show Height (H+2*e) (r*g^2) from by simpa only [pow_two, mul_assoc] using h) hscale
  have r₁ := op_const m (a+2) 1 hm h₁
  have r₂ := op_const s₁ (a+7) 2 h₁ h₂
  have r₃ := op_const s₂ (a+3) 0 h₂ h₃
  have e₄ : s₃.data (a+1) = (2 : ℚ)^b := by simp [s₃,s₂,s₁,Memory.putData_ne,hp]
  have r₄ : Block.Eval (Safe W) (.op (.copy (a+4) (a+1))) s₃ 1 s₄ := by
    have hr := op_copy s₃ (a+4) (a+1) h₃ (by rw [e₄]; exact h₄)
    simpa only [e₄] using hr
  have e₅ : s₄.data a * s₄.data (a+6) = r*g := by
    simp [s₄,s₃,s₂,s₁,Memory.putData_ne,r,g]
  have r₅ : Block.Eval (Safe W) (.op (.mul a a (a+6))) s₄ 1 s₅ := by
    have hr := op_mul s₄ a a (a+6) h₄ (by rw [e₅]; exact h₅)
    simpa only [e₅] using hr
  have e₆ : s₅.data a * s₅.data (a+6) = r*g^2 := by
    simp [s₅,s₄,s₃,s₂,s₁,Memory.putData_ne,r,g,pow_two,mul_assoc]
  have r₆ : Block.Eval (Safe W) (.op (.mul a a (a+6))) s₅ 1 s₆ := by
    have hr := op_mul s₅ a a (a+6) h₅ (by rw [e₆]; exact h₆)
    simpa only [e₆] using hr
  refine ⟨s₆, r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (.skip h₆)))))), ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals try simp [s₆,s₅,s₄,s₃,s₂,s₁,Memory.putData_ne,r,g]
  intro i hi
  try dsimp only [s₆,s₅,s₄,s₃,s₂,s₁]
  have hn {j} (hj₁ : a ≤ j) (hj₂ : j ≤ a+8) (h₁' : j ≠ a+1) (h₆' : j ≠ a+6) : i ≠ j :=
    protected_ne hi hj₁ hj₂ h₁' h₆'
  rw [Memory.putData_ne _ (hn (j:=a) (by omega) (by omega) (by omega) (by omega)),
      Memory.putData_ne _ (hn (j:=a) (by omega) (by omega) (by omega) (by omega)),
      Memory.putData_ne _ (hn (j:=a+4) (by omega) (by omega) (by omega) (by omega)),
      Memory.putData_ne _ (hn (j:=a+3) (by omega) (by omega) (by omega) (by omega)),
      Memory.putData_ne _ (hn (j:=a+7) (by omega) (by omega) (by omega) (by omega)),
      Memory.putData_ne _ (hn (j:=a+2) (by omega) (by omega) (by omega) (by omega))]
theorem sqrtBlock_correct (a counter limit b e H W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hne : counter ≠ limit) (hl : m.index limit = b)
    (hp : m.data (a+1) = (2 : ℚ)^b) (hg : m.data (a+6) = (2 : ℚ)^e)
    (hH : Height H (m.data a)) (hx₀ : 0 ≤ m.data a)
    (hx₁ : m.data a * m.data (a+6)^2 ≤ ((2 : ℚ)^b)^2 - 1)
    (hw : width b e H ≤ W) :
    ∃ t k, Block.Eval (Safe W) (sqrtBlock a counter limit) m k t ∧ k ≤ 10*b+10 ∧
      t.data (a+3) = sqrtUpper (m.data a) (m.data (a+6)) ∧
      (∀ i, i < a ∨ i = a+1 ∨ i = a+6 ∨ a+8 < i → t.data i = m.data i) ∧
      (∀ i, i ≠ counter → t.index i = m.index i) := by
  have hbin : 3+2*(2*b+1) ≤ W := (le_max_left ..).trans ((le_max_right ..).trans hw)
  have houtW : 3+2*(b+e) ≤ W := (le_max_right ..).trans ((le_max_right ..).trans hw)
  let x := m.data a * m.data (a+6)^2
  let r := Nat.sqrt (Nat.ceil x)
  have hx : 0 ≤ x := mul_nonneg hx₀ (sq_nonneg _)
  have hr : r < 2^b := by
    apply lt_of_not_ge
    intro h
    have h' := (candidate_iff x hx (2^b)).mp h
    push_cast at h'
    exact (not_lt_of_ge hx₁) h'
  obtain ⟨s, hinit, hsa, h1, h2, hz, hgap, hindex, hsf⟩ := init_correct a b e H W m hm hp hg hH hw
  let I (j : ℕ) (u : Memory ℚ) := Safe W u ∧ u.index counter = j ∧
    (∀ i, i ≠ counter → u.index i = m.index i) ∧
    (∀ i, Protected a i → u.data i = m.data i) ∧ u.data a = x ∧
    u.data (a+2) = 1 ∧ u.data (a+7) = 2 ∧ u.data (a+4) = (2 : ℚ)^(b-j) ∧
    ∃ lo : ℕ, u.data (a+3) = (lo : ℚ) ∧ lo ≤ r ∧ r < lo + 2^(b-j) ∧ lo + 2^(b-j) ≤ 2^b
  have hii : I 0 (s.putIndex counter 0) := by
    refine ⟨hinit.safe_end, by simp, fun i hi => by simp [hi, hindex], hsf, hsa, h1, h2, ?_,
      0, hz, Nat.zero_le _, ?_, ?_⟩
    · simpa using hgap
    · simpa using hr
    · simp
  obtain ⟨t, k, hk, hrun, _, _, hidx, hframe, _, t1, _, _, lo, tlo, hlo, hhi, _⟩ :=
    forRange_invariant (body := iteration a) counter limit b 7 I s hinit.safe_end hii
      (fun _ _ h => ⟨h.1, h.2.1, (h.2.2.1 _ hne.symm).trans hl⟩) (by
      intro j hj u ⟨hu, ui, uidx, uframe, ux, u1, u2, ugap, lo, ulo, hlow, hhigh, hcap⟩
      let g := 2^(b-(j+1))
      let v := lo + g
      have hsplit : 2^(b-j) = g+g := by
        have he : b-j = b-(j+1)+1 := by omega
        rw [he,pow_succ]
        dsimp [g]
        omega
      have gv : v ≤ 2^b := by dsimp [v]; omega
      have gg : g ≤ 2^b := by dsimp [g]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have he : u.data (a+4) / u.data (a+7) = (g : ℚ) := by
        rw [ugap,u2,show b-j = b-(j+1)+1 by omega,pow_succ]
        push_cast [g]
        ring
      let y₁ := u.putData (a+4) (g : ℚ)
      have h₁ : Safe W y₁ := safe_height hu (natHeight gg) (by omega)
      have r₁ : Block.Eval (Safe W) (.op (.div (a+4) (a+4) (a+7))) u 1 y₁ := by
        have hd := op_div u (a+4) (a+4) (a+7) (by rw [u2]; norm_num) hu (by rw [he]; exact h₁)
        simpa only [he] using hd
      have hAdd : y₁.data (a+3) + y₁.data (a+4) = (v : ℚ) := by
        simp [y₁, Memory.putData_ne, ulo, v]
      let y₂ := y₁.putData (a+5) (v : ℚ)
      have hvHeight := natHeight gv
      have h₂ : Safe W y₂ := safe_height h₁ hvHeight (by omega)
      have r₂ : Block.Eval (Safe W) (.op (.add (a+5) (a+3) (a+4))) y₁ 1 y₂ := by
        have ha := op_add y₁ (a+5) (a+3) (a+4) h₁ (by rw [hAdd]; exact h₂)
        simpa only [hAdd] using ha
      let y₃ := y₂.putData (a+8) ((v : ℚ)*(v : ℚ))
      have h₃ : Safe W y₃ := safe_height h₂ (hvHeight.mul hvHeight) (by omega)
      have hSq : y₂.data (a+5) * y₂.data (a+5) = (v : ℚ)*(v : ℚ) := by simp [y₂]
      have r₃ : Block.Eval (Safe W) (.op (.mul (a+8) (a+5) (a+5))) y₂ 1 y₃ := by
        have hs := op_mul y₂ (a+8) (a+5) (a+5) h₂ (by rw [hSq]; exact h₃)
        simpa only [hSq] using hs
      let y₄ := y₃.putData (a+8) ((v : ℚ)*(v : ℚ)-1)
      have hSub : y₃.data (a+8) - y₃.data (a+2) = (v : ℚ)*(v : ℚ)-1 := by
        simp [y₃,y₂,y₁,Memory.putData_ne,u1]
      have h₄ : Safe W y₄ := safe_height h₃ ((hvHeight.mul hvHeight).sub
        (natHeight (b:=0) (n:=1) (by decide))) (by omega)
      have r₄ : Block.Eval (Safe W) (.op (.sub (a+8) (a+8) (a+2))) y₃ 1 y₄ := by
        have hs := op_sub y₃ (a+8) (a+8) (a+2) h₃ (by rw [hSub]; exact h₄)
        simpa only [hSub] using hs
      let y₅ := y₄.putData (a+3) (v : ℚ)
      have h₅ : Safe W y₅ := safe_height h₄ hvHeight (by omega)
      have yv : y₄.data (a+5) = (v : ℚ) := by simp [y₄,y₃,y₂,Memory.putData_ne]
      have yt : (Cond.scalarLT (a+8) a).test y₄ = decide (v ≤ r) := by
        have he' : y₄.data a = x := by simp [y₄,y₃,y₂,y₁,Memory.putData_ne,ux]
        have hc : y₄.data (a+8) = (v : ℚ)^2-1 := by simp [y₄,pow_two]
        change decide (y₄.data (a+8) < y₄.data a) = _
        simp only [he', hc, ← candidate_iff x hx v, r]
      have r₅ : Block.Eval (Safe W) (.op (.copy (a+3) (a+5))) y₄ 1 y₅ := by
        have hc := op_copy y₄ (a+3) (a+5) h₄ (by rw [yv]; exact h₅)
        simpa only [yv] using hc
      let cond := Cond.scalarLT (a+8) a
      let out := if v ≤ r then y₅ else y₄
      let z := if v ≤ r then v else lo
      have hb : ∃ l ≤ 3, Block.Eval (Safe W)
          (.branch cond (.op (.copy (a+3) (a+5))) .skip) y₄ l out := by
        by_cases h : v ≤ r
        · have ht : cond.test y₄ = true := by simpa [cond, h] using yt
          exact ⟨3, le_rfl, by simpa only [out, ite_eq_left h] using
            (Block.Eval.branchTrue (b := .skip) ht r₅)⟩
        · have ht : cond.test y₄ = false := by simpa [cond, h] using yt
          exact ⟨1, by decide, by simpa only [out, ite_eq_right h] using
            (Block.Eval.branchFalse (a := .op (.copy (a+3) (a+5))) ht (.skip h₄))⟩
      obtain ⟨l, hcost, r₆⟩ := hb
      have hOutI : out.index = u.index := by by_cases h : v ≤ r <;> simp [out,h,y₅,y₄,y₃,y₂,y₁]
      have hOut (i : ℕ) (h₄' : i ≠ a+4) (h₅' : i ≠ a+5) (h₈' : i ≠ a+8) (h₃' : i ≠ a+3) :
          out.data i = u.data i := by
        by_cases h : v ≤ r <;>
          simp only [out, h, ite_true, ite_false, y₅,y₄,y₃,y₂,y₁,
            Memory.putData_ne _ h₄',Memory.putData_ne _ h₅',Memory.putData_ne _ h₈',Memory.putData_ne _ h₃']
      have hLo : out.data (a+3) = (z : ℚ) := by
        by_cases h : v ≤ r <;> simp [out,z,h,y₅,y₄,y₃,y₂,y₁,Memory.putData_ne,ulo]
      have hG : out.data (a+4) = (2 : ℚ)^(b-(j+1)) := by
        by_cases h : v ≤ r <;> simp [out,h,y₅,y₄,y₃,y₂,y₁,Memory.putData_ne,g]
      refine ⟨out, 1+(1+(1+(1+l))), by omega, r₁.seq (r₂.seq (r₃.seq (r₄.seq r₆))),
        r₆.safe_end, by simp [hOutI,ui], fun i h => by simp [h,hOutI,uidx i h],
        ?_, ?_, ?_, ?_, hG, z, hLo, ?_, ?_, ?_⟩
      · intro i hi
        have ne (j : ℕ) (hj : a ≤ j) (hj' : j ≤ a+8) (h₁ : j ≠ a+1) (h₆ : j ≠ a+6) : i ≠ j :=
          protected_ne hi hj hj' h₁ h₆
        rw [Memory.putIndex_data, hOut i (ne _ (by omega) (by omega) (by omega) (by omega))
          (ne _ (by omega) (by omega) (by omega) (by omega)) (ne _ (by omega) (by omega) (by omega) (by omega))
          (ne _ (by omega) (by omega) (by omega) (by omega)),uframe i hi]
      · exact (hOut a (by omega) (by omega) (by omega) (by omega)).trans ux
      · exact (hOut _ (by omega) (by omega) (by omega) (by omega)).trans u1
      · exact (hOut _ (by omega) (by omega) (by omega) (by omega)).trans u2
      all_goals
        by_cases h : v ≤ r <;> simp only [z, h, ite_true, ite_false] <;>
          dsimp only [v] at h ⊢ <;> omega)
  have hEq : lo = r := by simp at hhi; omega
  have hroot : t.data (a+3) = (r : ℚ) := by rw [tlo,hEq]
  have hgrid : t.data (a+6) = (2 : ℚ)^e := (hframe _ (Or.inr (Or.inr (Or.inl rfl)))).trans hg
  have ht : Safe W t := hrun.safe_end
  let y := t.putData (a+3) ((r+1 : ℕ) : ℚ)
  have hRH := natHeight (b:=b) (n:=r+1) (by omega)
  have hY : Safe W y := safe_height ht hRH (by omega)
  have hSum : t.data (a+3) + t.data (a+2) = ((r+1 : ℕ) : ℚ) := by simp [hroot,t1]
  have rY : Block.Eval (Safe W) (.op (.add (a+3) (a+3) (a+2))) t 1 y := by
    have hs := op_add t (a+3) (a+3) (a+2) ht (by rw [hSum]; exact hY)
    simpa only [hSum] using hs
  let z := y.putData (a+3) (((r+1 : ℕ) : ℚ) / (2 : ℚ)^e)
  have hZ : Safe W z := safe_height hY (hRH.div (powHeight e)) houtW
  have yGrid : y.data (a+6) = (2 : ℚ)^e := by simp [y,Memory.putData_ne,hgrid]
  have hDiv : y.data (a+3) / y.data (a+6) = ((r+1 : ℕ) : ℚ) / (2 : ℚ)^e := by simp [y,hgrid]
  have rZ : Block.Eval (Safe W) (.op (.div (a+3) (a+3) (a+6))) y 1 z := by
    have hd := op_div y (a+3) (a+3) (a+6) (by rw [yGrid]; positivity) hY (by rw [hDiv]; exact hZ)
    simpa only [hDiv] using hd
  refine ⟨z, 6+(k+2), hinit.seq (hrun.seq (rY.seq (rZ.seq (.skip hZ)))), by omega, ?_, ?_, hidx⟩
  · simp [z,sqrtUpper,x,r,hg]
  · intro i hi
    have hn : i ≠ a+3 := protected_ne hi (by omega) (by omega) (by omega) (by omega)
    simp only [z,y,Memory.putData_ne _ hn,hframe i hi]
theorem fragment_correct (a counter limit b e H W : ℕ) (m : Memory ℚ)
    (hm : Safe W m) (hne : counter ≠ limit) (hl : m.index limit = b)
    (hg : m.data (a+6) = (2 : ℚ)^e) (hH : Height H (m.data a)) (hx₀ : 0 ≤ m.data a)
    (hx₁ : m.data a * m.data (a+6)^2 ≤ ((2 : ℚ)^b)^2 - 1)
    (hw : width b e H ≤ W) :
    ∃ t, (fragment a counter limit).Run (fun q : ℚ => ratBits q ≤ W) m (14*b+13) t ∧
      t.data (a+3) = sqrtUpper (m.data a) (m.data (a+6)) ∧
      (∀ i, i < a ∨ i = a+6 ∨ a+8 < i → t.data i = m.data i) ∧
      (∀ i, i ≠ counter → t.index i = m.index i) := by

  have hbin : 3+2*(2*b+1) ≤ W := (le_max_left ..).trans ((le_max_right ..).trans hw)
  obtain ⟨s, hp, hs, hd, hi⟩ := pow2_correct (a+1) counter limit b W m hm hne hl (by omega)
  have sa : s.data a = m.data a := hd _ (by omega)
  have sg : s.data (a+6) = m.data (a+6) := hd _ (by omega)
  obtain ⟨t,k,hr,hk,hout,ht,hit⟩ := sqrtBlock_correct a counter limit b e H W s hp.safe_end hne
    ((hi limit hne.symm).trans hl) hs (sg.trans hg) (by simpa [sa] using hH)
    (by simpa [sa] using hx₀) (by simpa [sa,sg] using hx₁) hw
  have run : (fragment a counter limit).Run (fun q : ℚ => ratBits q ≤ W) m (4*b+3+k) t :=
    Fragment.Run.ofBlock (hp.seq hr)
  refine ⟨t, run.mono (by omega), by simpa [sa,sg] using hout, ?_, fun i h => (hit i h).trans (hi i h)⟩
  intro i h
  exact (ht i (by omega)).trans (hd i (by omega))

theorem fragment_fixedAccess (a counter limit : ℕ) :
    Fragment.FixedAccess (fragment a counter limit) := by
  unfold fragment
  infer_instance

end EF1FPO.V5EllipsoidSqrt
