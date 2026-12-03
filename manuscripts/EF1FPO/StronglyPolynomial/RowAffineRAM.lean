import EF1FPO.StronglyPolynomial.ShortScaleRAM
import EF1FPO.StronglyPolynomial.CutoffRAM

/-! Native affine wrappers shared by the strict and grid row evaluators. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open OAI.Optimization.LinearProgramming RAM RAM.Callable EF1FPO.V5RamSize

namespace EF1FPO.V5RowAffineRAM

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) := V5ScalarEnvelope.Safe W
abbrev Eval (W : ℕ) := Block.Eval (Safe W)
open Block.Eval
open V5ShortTrialEnvelope (normalizeReply requestScalars replyScalars Rescale budget)

/-- The decoder owns 26/28 after the short scale has set up the public precisions. -/
def saveBias : Block := .op (.addrCopy 102 28)

def requestCell : Block := .straight
  [.load 2 92, .div 2 2 1, .mul 2 64 2, .store 94 2, .incr 92 92, .incr 94 94]

def request : Block := .seq (V5EllipsoidRAM.pow2 1 90 26)
  (.seq (.straight [.addrCopy 92 72, .addrCopy 94 104]) (.forRange 90 76 requestCell))

def requestFragment : Fragment := .ofBlock request

def requestCost (n p : ℕ) : ℕ := 4*p + 9*n + 7

/-- The ordinary rival batch can pass its result via an indexed array; the
cutoff kernel passes the value component directly in scalar 0. -/
def readRow (indirect : Bool) : RAM.Instr := if indirect then .load 3 100 else .copy 3 0

def affine (indirect : Bool) : Block := .straight
  [readRow indirect, .const 4 1, .div 5 4 5, .sub 6 4 5, .mul 6 6 3,
   .mul 7 5 64, .add 8 6 7, .div 8 8 64, .mul 8 8 13,
   .incr 94 96]

def reply (indirect : Bool) : Block := .seq (V5EllipsoidRAM.pow2 5 90 102) <|
  .seq (V5EllipsoidRAM.pow2 13 90 28) <| .seq (V5EllipsoidRAM.pow2 9 90 96) <|
  .seq (affine indirect) <| .seq (V5EllipsoidRAM.binaryFloor 8 90 94) (.op (.store 98 11))

def replyFragment (indirect : Bool) : Fragment := .ofBlock (reply indirect)

def replyCost (b s f : ℕ) : ℕ := 4*b + 4*s + 11*f + 33

def RequestFrame (m t : Mem) (n : ℕ) : Prop :=
  (∀ r, r ≠ 1 → r ≠ 2 → (r < m.index 104 ∨ m.index 104+n ≤ r) → t.data r = m.data r) ∧
  ∀ r, r ≠ 90 → r ≠ 92 → r ≠ 94 → t.index r = m.index r

def ReplyFrame (m t : Mem) : Prop :=
  (∀ r, (r < 3 ∨ 13 < r) → r ≠ m.index 98 → t.data r = m.data r) ∧
  ∀ r, r ≠ 90 → r ≠ 94 → t.index r = m.index r

theorem saveBias_correct {W : ℕ} (m : Mem) (h : Safe W m) :
    Eval W saveBias m 1 (m.putIndex 102 (m.index 28)) :=
  op_addrCopy m 102 28 h (h.putIndex 102 _)

theorem request_fixedAccess : requestFragment.FixedAccess := by
  unfold requestFragment request requestCell
  infer_instance

theorem reply_fixedAccess (indirect : Bool) : (replyFragment indirect).FixedAccess := by
  unfold replyFragment reply affine
  infer_instance

theorem request_correct {n C W p : ℕ} (a : GridNumerator n) (m : Mem) (safe : Safe W m)
    (hn : m.index 76 = n) (hp : m.index 26 = p) (hC : m.data 64 = C)
    (lo : 65 ≤ m.index 72) (sep : m.index 72 + n ≤ m.index 104)
    (src : ∀ i : Fin n, m.data (m.index 72+i.val) = (a i : ℚ)) (powWidth : 3+p ≤ W)
    (width : ∀ i : Fin n, ∀ q ∈ requestScalars C p (a i), ratBits q ≤ W) :
    ∃ t, Eval W request m (requestCost n p) t ∧
      (∀ i : Fin n, t.data (m.index 104+i.val) = V5TrialDriver.trialInput C p a i) ∧
      RequestFrame m t n := by
  obtain ⟨u, ru, u1, ud, ui⟩ := V5EllipsoidRAM.pow2_correct 1 90 26 p W m safe (by decide) hp powWidth
  change Eval W _ _ _ _ at ru
  let A := m.index 72
  let B := m.index 104
  have u72 := ui 72 (by decide)
  have u82 := ui 104 (by decide)
  have hn' := (ui 76 (by decide)).trans hn
  have u64 := (ud 64 (by decide)).trans hC
  let I (j : ℕ) (t : Mem) := Safe W t ∧ t.index 90 = j ∧ t.index 92 = A+j ∧ t.index 94 = B+j ∧
    (∀ i : Fin n, i.val < j → t.data (B+i.val) = V5TrialDriver.trialInput C p a i) ∧
    (∀ i, i ≠ 2 → (i < B ∨ B+j ≤ i) → t.data i = u.data i) ∧
    ∀ i, i ≠ 90 → i ≠ 92 → i ≠ 94 → t.index i = u.index i
  let v := u.putIndex 92 A
  let v' := v.putIndex 94 B
  have sv : Safe W v := ru.safe_end.putIndex _ _
  have sv' : Safe W v' := sv.putIndex _ _
  have rv : Eval W (Block.straight [.addrCopy 92 72, .addrCopy 94 104]) u 2 v' := by
    have r₁ : Eval W (.op (.addrCopy 92 72)) u 1 v := by
      simpa only [v,A,u72] using op_addrCopy u 92 72 ru.safe_end (u72 ▸ sv)
    have r₂ : Eval W (.op (.addrCopy 94 104)) v 1 v' := by
      have he : v.index 104 = B := by simp [v,B,u82]
      simpa only [he,v'] using op_addrCopy v 94 104 sv (he ▸ sv')
    exact r₁.seq (r₂.seq (.skip sv'))
  have init : I 0 (v'.putIndex 90 0) := by
    refine ⟨sv'.putIndex _ _, by simp, by simp [v',v], by simp [v',v], ?_, ?_, ?_⟩
    · intro i h; omega
    · intro i _ _; rfl
    · intro i h90 h92 h94; simp [v',v,h90,h92,h94]
  have loop (j : ℕ) (hj : j < n) (t : Mem) (ht : I j t) :
      ∃ w, Eval W requestCell t 6 w ∧ I (j+1) (w.putIndex 90 (w.index 90+1)) := by
    obtain ⟨st,t90,t92,t94,done,df,ix⟩ := ht
    let i : Fin n := ⟨j,hj⟩
    let raw : ℚ := a i
    let dy := raw * ((2 : ℚ)^p)⁻¹
    let z := V5TrialDriver.trialInput C p a i
    have src' : t.data (t.index 92) = raw := by
      rw [t92,df _ (by omega) (Or.inl (by omega)), ud _ (by omega)]
      exact src i
    have t1 : t.data 1 = (2 : ℚ)^p := (df 1 (by decide) (Or.inl (by omega))).trans u1
    have t64 : t.data 64 = C := (df 64 (by decide) (Or.inl (by omega))).trans u64
    let a₀ := t.putData 2 raw
    let a₁ := a₀.putData 2 dy
    let a₂ := a₁.putData 2 z
    let a₃ := a₂.putData (B+j) z
    let a₄ := a₃.putIndex 92 (A+j+1)
    let w := a₄.putIndex 94 (B+j+1)
    have s₀ : Safe W a₀ := st.putData _ (src' ▸ st (t.index 92))
    have s₁ : Safe W a₁ := s₀.putData _ (width i _ (by simp [requestScalars,dy,raw]))
    have bz : ratBits z ≤ W := width i _ (by simp [requestScalars,z,V5TrialDriver.trialInput])
    have s₂ : Safe W a₂ := s₁.putData _ bz
    have s₃ : Safe W a₃ := s₂.putData _ bz
    have r₀ : Eval W (.op (.load 2 92)) t 1 a₀ := by
      simpa only [a₀,src'] using op_load t 2 92 st (src' ▸ s₀)
    have r₁ : Eval W (.op (.div 2 2 1)) a₀ 1 a₁ := by
      have hp' : a₀.data 1 ≠ 0 := by simp [a₀,t1]
      have eq : a₀.putData 2 (a₀.data 2 / a₀.data 1) = a₁ := by simp [a₀,a₁,dy,t1,div_eq_mul_inv]
      rw [← eq]; exact op_div _ _ _ _ hp' s₀ (eq.symm ▸ s₁)
    have r₂ : Eval W (.op (.mul 2 64 2)) a₁ 1 a₂ := by
      have eq : a₁.putData 2 (a₁.data 64 * a₁.data 2) = a₂ := by
        simp [a₁,a₀,a₂,dy,z,raw,t64,V5TrialDriver.trialInput]
      rw [← eq]; exact op_mul _ _ _ _ s₁ (eq.symm ▸ s₂)
    have r₃ : Eval W (.op (.store 94 2)) a₂ 1 a₃ := by
      have eq : a₂.putData (a₂.index 94) (a₂.data 2) = a₃ := by simp [a₃,a₂,a₁,a₀,t94]
      rw [← eq]; exact op_store _ _ _ s₂ (eq.symm ▸ s₃)
    have r₄ : Eval W (.op (.incr 92 92)) a₃ 1 a₄ := by
      have eq : a₃.putIndex 92 (a₃.index 92+1) = a₄ := by simp [a₄,a₃,a₂,a₁,a₀,t92]
      rw [← eq]; exact op_incr _ _ _ s₃ (s₃.putIndex _ _)
    have r₅ : Eval W (.op (.incr 94 94)) a₄ 1 w := by
      have eq : a₄.putIndex 94 (a₄.index 94+1) = w := by simp [w,a₄,a₃,a₂,a₁,a₀,t94]
      rw [← eq]; exact op_incr _ _ _ r₄.safe_end (r₄.safe_end.putIndex _ _)
    refine ⟨w,r₀.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (.skip r₅.safe_end)))))),
      r₅.safe_end.putIndex _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [w,a₄,a₃,a₂,a₁,a₀,t90]
    · simp [w,a₄,Nat.add_assoc]
    · simp [w,Nat.add_assoc]
    · intro k hk
      by_cases eq : k.val = j
      · obtain rfl : k = i := Fin.ext eq
        simp [w,a₄,a₃,i,z]
      · have ne : B+k.val ≠ B+j := by omega
        have ne' : B+k.val ≠ 2 := by omega
        change a₃.data (B+k.val) = _
        rw [show a₃.data (B+k.val) = t.data (B+k.val) by
          dsimp [a₃,a₂,a₁,a₀]; rw [Memory.putData_ne _ ne _, Memory.putData_ne _ ne' _,
            Memory.putData_ne _ ne' _, Memory.putData_ne _ ne' _]]
        exact done k (by omega)
    · intro k hk h
      have ne : k ≠ B+j := by rcases h with h|h <;> omega
      have h' : k < B ∨ B+j ≤ k := by rcases h with h|h <;> omega
      simpa [w,a₄,a₃,a₂,a₁,a₀,hk,ne] using df k hk h'
    · intro k h90 h92 h94
      simpa [w,a₄,a₃,a₂,a₁,a₀,h90,h92,h94] using ix k h90 h92 h94
  obtain ⟨t, rt, _, _, _, _, hit, df, ix⟩ := forRange_invariant_exact (safe := Safe W) (body := requestCell)
    90 76 n 6 I v' sv' init (by
      intro j t ht
      exact ⟨ht.1, ht.2.1, (ht.2.2.2.2.2.2 _ (by decide) (by decide) (by decide)).trans hn'⟩) loop
  refine ⟨t, ?_, fun i => hit i i.isLt, ?_, ?_⟩
  · unfold request requestCost
    convert ru.seq (rv.seq rt) using 1 <;> omega
  · intro i h1 h2 hb
    exact (df i h2 hb).trans (ud i h1)
  · intro i h90 h92 h94
    exact (ix i h90 h92 h94).trans (ui i h90)

private theorem affine_correct {C b s f W : ℕ} (indirect : Bool) (y : ℚ) (m : Mem)
    (safe : Safe W m) (src : (if indirect then m.data (m.index 100) else m.data 0) = y)
    (hC : m.data 64 = C) (nz : (C : ℚ) ≠ 0) (hf : m.index 96 = f)
    (hb : m.data 5 = (2 : ℚ)^b) (hs : m.data 13 = (2 : ℚ)^s)
    (unitWidth : 4 ≤ W) (width : ∀ q ∈ replyScalars C b s y, ratBits q ≤ W) :
    ∃ t, Eval W (affine indirect) m 10 t ∧
      t.data 8 = normalizeReply C b y * (2 : ℚ)^s ∧
      t.index 94 = f+1 ∧ (∀ r, r < 3 ∨ 8 < r → t.data r = m.data r) ∧
      ∀ r, r ≠ 94 → t.index r = m.index r := by
  let d := ((2 : ℚ)^b)⁻¹
  let u := (1-d)*y
  let v := d*(C : ℚ)
  let z := normalizeReply C b y
  have hz : (u+v)/(C : ℚ) = z := rfl
  have w1 : ratBits (1 : ℚ) ≤ W := (show ratBits (1 : ℚ) ≤ 4 by decide).trans unitWidth
  let m₀ := m.putData 3 y
  let m₁ := m₀.putData 4 1
  let m₂ := m₁.putData 5 d
  let m₃ := m₂.putData 6 (1-d)
  let m₄ := m₃.putData 6 u
  let m₅ := m₄.putData 7 v
  let m₆ := m₅.putData 8 (u+v)
  let m₇ := m₆.putData 8 z
  let m₈ := m₇.putData 8 (z*(2 : ℚ)^s)
  let t := m₈.putIndex 94 (f+1)
  have s₀ : Safe W m₀ := safe.putData _ (width _ (by simp [replyScalars]))
  have s₁ : Safe W m₁ := s₀.putData _ w1
  have s₂ : Safe W m₂ := s₁.putData _ (width _ (by simp [replyScalars,d]))
  have s₃ : Safe W m₃ := s₂.putData _ (width _ (by simp [replyScalars,d]))
  have s₄ : Safe W m₄ := s₃.putData _ (width _ (by simp [replyScalars,u,d]))
  have s₅ : Safe W m₅ := s₄.putData _ (width _ (by simp [replyScalars,v,d]))
  have s₆ : Safe W m₆ := s₅.putData _ (width _ (by simp [replyScalars,u,v,d]))
  have s₇ : Safe W m₇ := s₆.putData _ (width _ (by simp [replyScalars,z]))
  have s₈ : Safe W m₈ := s₇.putData _ (width _ (by simp [replyScalars,z]))
  have r₀ : Eval W (.op (readRow indirect)) m 1 m₀ := by
    cases indirect
    · simp only [Bool.false_eq_true, ite_false] at src
      simpa only [readRow, Bool.false_eq_true, ite_false, src, m₀] using op_copy m 3 0 safe (src ▸ s₀)
    · simp only [ite_true] at src
      simpa only [readRow, ite_true, src, m₀] using op_load m 3 100 safe (src ▸ s₀)
  have r₁ := op_const m₀ 4 1 s₀ s₁
  have r₂ : Eval W (.op (.div 5 4 5)) m₁ 1 m₂ := by
    have hn : m₁.data 5 ≠ 0 := by simp [m₁,m₀,hb]
    have e : m₁.putData 5 (m₁.data 4 / m₁.data 5) = m₂ := by simp [m₂,m₁,m₀,d,hb]
    rw [← e]; exact op_div _ _ _ _ hn s₁ (e.symm ▸ s₂)
  have r₃ : Eval W (.op (.sub 6 4 5)) m₂ 1 m₃ := by
    have e : m₂.putData 6 (m₂.data 4 - m₂.data 5) = m₃ := by simp [m₃,m₂,m₁,m₀]
    rw [← e]; exact op_sub _ _ _ _ s₂ (e.symm ▸ s₃)
  have r₄ : Eval W (.op (.mul 6 6 3)) m₃ 1 m₄ := by
    have e : m₃.putData 6 (m₃.data 6 * m₃.data 3) = m₄ := by simp [m₄,m₃,m₂,m₁,m₀,u]
    rw [← e]; exact op_mul _ _ _ _ s₃ (e.symm ▸ s₄)
  have r₅ : Eval W (.op (.mul 7 5 64)) m₄ 1 m₅ := by
    have e : m₄.putData 7 (m₄.data 5 * m₄.data 64) = m₅ := by simp [m₅,m₄,m₃,m₂,m₁,m₀,v,hC]
    rw [← e]; exact op_mul _ _ _ _ s₄ (e.symm ▸ s₅)
  have r₆ : Eval W (.op (.add 8 6 7)) m₅ 1 m₆ := by
    have e : m₅.putData 8 (m₅.data 6 + m₅.data 7) = m₆ := by simp [m₆,m₅,m₄]
    rw [← e]; exact op_add _ _ _ _ s₅ (e.symm ▸ s₆)
  have r₇ : Eval W (.op (.div 8 8 64)) m₆ 1 m₇ := by
    have h64 : m₆.data 64 = C := by simp [m₆,m₅,m₄,m₃,m₂,m₁,m₀,hC]
    have e : m₆.putData 8 (m₆.data 8 / m₆.data 64) = m₇ := by
      rw [h64, show m₆.data 8 = u+v by simp [m₆], hz]
    rw [← e]; exact op_div _ _ _ _ (h64.symm ▸ nz) s₆ (e.symm ▸ s₇)
  have r₈ : Eval W (.op (.mul 8 8 13)) m₇ 1 m₈ := by
    have e : m₇.putData 8 (m₇.data 8 * m₇.data 13) = m₈ := by simp [m₈,m₇,m₆,m₅,m₄,m₃,m₂,m₁,m₀,hs]
    rw [← e]; exact op_mul _ _ _ _ s₇ (e.symm ▸ s₈)
  have r₉ : Eval W (.op (.incr 94 96)) m₈ 1 t := by
    have e : m₈.putIndex 94 (m₈.index 96 + 1) = t := by simp [t,m₈,m₇,m₆,m₅,m₄,m₃,m₂,m₁,m₀,hf]
    rw [← e]; exact op_incr _ _ _ s₈ (s₈.putIndex _ _)
  refine ⟨t,r₀.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq (r₈.seq
    (r₉.seq (.skip r₉.safe_end)))))))))), by simp [t,m₈,z], by simp [t], ?_, ?_⟩
  · intro r h
    have d₃ : r ≠ 3 := by omega
    have d₄ : r ≠ 4 := by omega
    have d₅ : r ≠ 5 := by omega
    have d₆ : r ≠ 6 := by omega
    have d₇ : r ≠ 7 := by omega
    have d₈ : r ≠ 8 := by omega
    simp [t,m₈,m₇,m₆,m₅,m₄,m₃,m₂,m₁,m₀,d₃,d₄,d₅,d₆,d₇,d₈]
  · intro r hr
    simp [t,m₈,m₇,m₆,m₅,m₄,m₃,m₂,m₁,m₀,hr]

theorem reply_correct {C b s f W : ℕ} (indirect : Bool) (y : ℚ) (m : Mem) (safe : Safe W m)
    (src : (if indirect then m.data (m.index 100) else m.data 0) = y)
    (srcLo : indirect = true → 14 ≤ m.index 100)
    (hC : m.data 64 = C) (nz : (C : ℚ) ≠ 0) (hb : m.index 102 = b) (hs : m.index 28 = s)
    (hf : m.index 96 = f) (powWidth : 3 + max b (max s f) ≤ W)
    (width : ∀ q ∈ replyScalars C b s y, ratBits q ≤ W)
    (floorWidth : max 4 (3+f) ≤ W)
    (lower : -(2 : ℚ)^f ≤ normalizeReply C b y * (2 : ℚ)^s)
    (upper : normalizeReply C b y * (2 : ℚ)^s < (2 : ℚ)^f) :
    ∃ t, Eval W (reply indirect) m (replyCost b s f) t ∧
      t.data (m.index 98) = (⌊normalizeReply C b y * (2 : ℚ)^s⌋ : ℚ) ∧ ReplyFrame m t := by
  have wb : 3+b ≤ W := (Nat.add_le_add_left (le_max_left ..) _).trans powWidth
  have ws : 3+s ≤ W := (Nat.add_le_add_left ((le_max_left s f).trans (le_max_right ..)) _).trans powWidth
  have wf : 3+f ≤ W := (le_max_right 4 (3+f)).trans floorWidth
  obtain ⟨a, ra, a5, ad, ai⟩ := V5EllipsoidRAM.pow2_correct 5 90 102 b W m safe (by decide) hb wb
  obtain ⟨u, ru, u13, ud, ui⟩ := V5EllipsoidRAM.pow2_correct 13 90 28 s W a ra.safe_end
    (by decide) ((ai 28 (by decide)).trans hs) ws
  obtain ⟨v, rv, v9, vd, vi⟩ := V5EllipsoidRAM.pow2_correct 9 90 96 f W u ru.safe_end
    (by decide) ((ui 96 (by decide)).trans ((ai 96 (by decide)).trans hf)) wf
  change Eval W _ _ _ _ at ra ru rv
  have idx (i : ℕ) (h : i ≠ 90) : v.index i = m.index i := (vi i h).trans ((ui i h).trans (ai i h))
  have dat (i : ℕ) (h5 : i ≠ 5) (h9 : i ≠ 9) (h13 : i ≠ 13) : v.data i = m.data i :=
    (vd i h9).trans ((ud i h13).trans (ad i h5))
  have src' : (if indirect then v.data (v.index 100) else v.data 0) = y := by
    cases indirect
    · simpa only [Bool.false_eq_true,ite_false,dat 0 (by decide) (by decide) (by decide)] using src
    · have lo := srcLo rfl
      change v.data (v.index 100) = y
      rw [idx 100 (by decide), dat _ (by omega) (by omega) (by omega)]
      exact src
  obtain ⟨x, rx, x8, x94, xd, xi⟩ := affine_correct indirect y v rv.safe_end src'
    ((dat 64 (by decide) (by decide) (by decide)).trans hC) nz ((idx 96 (by decide)).trans hf)
    ((vd 5 (by decide)).trans ((ud 5 (by decide)).trans a5)) ((vd 13 (by decide)).trans u13)
    ((le_max_left 4 (3+f)).trans floorWidth) width
  obtain ⟨q, rq, q11, qd, qi⟩ := V5EllipsoidRAM.binaryFloor_correct 8 90 94 f W x rx.safe_end
    (by decide) x94 ((xd 9 (by decide)).trans v9) (x8.symm ▸ lower) (x8.symm ▸ upper) floorWidth
  change Eval W _ _ _ _ at rq
  have qi98 : q.index 98 = m.index 98 := (qi 98 (by decide)).trans ((xi 98 (by decide)).trans (idx 98 (by decide)))
  let t := q.putData (q.index 98) (q.data 11)
  have rs : Eval W (.op (.store 98 11)) q 1 t :=
    op_store _ _ _ rq.safe_end (rq.safe_end.putData _ (rq.safe_end 11))
  refine ⟨t, ?_, by simp [t,qi98,q11,x8], ?_, ?_⟩
  · unfold reply replyCost
    convert ra.seq (ru.seq (rv.seq (rx.seq (rq.seq rs)))) using 1 <;> omega
  · intro i hi ho
    have e₁ : i < 10 ∨ 13 < i := by omega
    have e₂ : i < 3 ∨ 8 < i := by omega
    simpa [t,qi98,ho] using (qd i e₁).trans ((xd i e₂).trans (dat i (by omega) (by omega) (by omega)))
  · intro i h90 h94
    exact (qi i h90).trans ((xi i h94).trans (idx i h90))

/-- Compiled request transform with the auditor's common width budget. -/
theorem request_bounded {n C W N L B p : ℕ} (a : GridNumerator n) (m : Mem) (safe : Safe W m)
    (hN : 0 < N) (hnN : n ≤ N) (hL : L ≤ N) (hB : B ≤ N) (hCpos : 0 < C) (hscale : C ≤ 2^L)
    (hpB : p ≤ B) (fits : ∀ i, (a i).natAbs ≤ 2^(B+1)) (wide : budget N ≤ W)
    (hn : m.index 76 = n) (hp : m.index 26 = p) (hC : m.data 64 = C)
    (lo : 65 ≤ m.index 72) (sep : m.index 72+n ≤ m.index 104)
    (src : ∀ i : Fin n, m.data (m.index 72+i.val) = (a i : ℚ)) :
    ∃ t, requestFragment.Run (fun q => ratBits q ≤ W) m (13*N+7) t ∧
      (∀ i : Fin n, t.data (m.index 104+i.val) = V5TrialDriver.trialInput C p a i) ∧ RequestFrame m t n := by
  have w : 3+p ≤ W := by
    have hpow : N ≤ N ^ 7 := by simpa using (Nat.pow_le_pow_right hN (by decide : 1 ≤ 7))
    unfold budget at wide
    omega
  have widths (i : Fin n) := V5ShortTrialEnvelope.rescale_safety (H := 0) (s := 0)
    hN hnN hL hB (Nat.zero_le N) hCpos hscale hpB (Nat.zero_le B) (a i) (fits i) 0
    (show Height 0 (0 : ℚ) by unfold Height; decide)
  obtain ⟨t,run,out,frame⟩ := request_correct a m safe hn hp hC lo sep src w
    (fun i q hq => ((widths i).request q hq).trans wide)
  refine ⟨t, (Fragment.Run.ofBlock run).mono ?_, out, frame⟩
  unfold requestCost
  omega

/-- Read the rational row value and write precisely the codec's signed reply. -/
theorem replyGrid_correct {n C W N L B H p s : ℕ} (indirect : Bool)
    (F : (Fin n → ℚ) → Fin n → ℚ) (a : GridNumerator n) (i : Fin n) (m : Mem) (safe : Safe W m)
    (hN : 0 < N) (hnN : n ≤ N) (hL : L ≤ N) (hB : B ≤ N) (hH : H ≤ N)
    (hCpos : 0 < C) (hscale : C ≤ 2^L) (hpB : p ≤ B) (hsB : s ≤ B)
    (fit : (a i).natAbs ≤ 2^(B+1)) (short : Height H (F (V5TrialDriver.trialInput C p a) i))
    (wide : budget N ≤ W) (srcLo : indirect = true → 14 ≤ m.index 100)
    (src : (if indirect then m.data (m.index 100) else m.data 0) = F (V5TrialDriver.trialInput C p a) i)
    (hC : m.data 64 = C) (hb : m.index 102 = V5TrialDriver.biasBits n C)
    (hs : m.index 28 = s) (hf : m.index 96 = 24*N+1) :
    ∃ t, (replyFragment indirect).Run (fun q => ratBits q ≤ W) m (292*N+44) t ∧
      t.data (m.index 98) = (V5TrialDriver.replyGrid F C (V5TrialDriver.biasBits n C) p s a i : ℚ) ∧
      ReplyFrame m t := by
  let b := V5TrialDriver.biasBits n C
  have bn : b ≤ 6*N := (V5ShortTrialEnvelope.bias_le hscale).trans (by omega)
  let y := F (V5TrialDriver.trialInput C p a) i
  have envelope := V5ShortTrialEnvelope.rescale_safety hN hnN hL hB hH hCpos hscale hpB hsB (a i) fit y short
  have fw := envelope.floorScratch.trans wide
  have pw : 3 + max b (max s (24*N+1)) ≤ W := by omega
  obtain ⟨t,run,out,frame⟩ := reply_correct indirect y m safe src srcLo hC envelope.nonzero hb hs hf pw
    (fun q hq => (envelope.reply q hq).trans wide) fw envelope.floorLower envelope.floorUpper
  refine ⟨t, (Fragment.Run.ofBlock run).mono ?_, out, frame⟩
  unfold replyCost
  change 4*b + 4*s + 11*(24*N+1) + 33 ≤ 292*N+44
  omega

end EF1FPO.V5RowAffineRAM
