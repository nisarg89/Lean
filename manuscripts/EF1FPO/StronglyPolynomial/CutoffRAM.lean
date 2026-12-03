import EF1FPO.StronglyPolynomial.CutoffRAMSpec
import EF1FPO.StronglyPolynomial.RamSize
import EF1FPO.StronglyPolynomial.StrictRecorder
import EF1FPO.StronglyPolynomial.LocalDataFrame

/-! Read-only strided scans and charged native execution of the cutoff gate. -/

set_option autoImplicit false
open scoped BigOperators

namespace EF1FPO.V5CutoffRAM

open OAI.Optimization.LinearProgramming.RAM Block
open Prod.Lex

private abbrev E (P : ℚ → Prop) := Block.Eval (Memory.AllData P)

private def Step (P : ℚ → Prop) (b : Block) (m : Mem) (c : ℕ) (t : Mem) : Prop :=
  ∃ k ≤ c, E P b m k t

private theorem Step.seq {P : ℚ → Prop} {a b : Block} {m t u : Mem} {c d : ℕ}
    (h : Step P a m c t) (g : Step P b t d u) : Step P (.seq a b) m (c+d) u := by
  obtain ⟨k,hk,hr⟩ := h
  obtain ⟨l,hl,hs⟩ := g
  exact ⟨k+l, Nat.add_le_add hk hl, hr.seq hs⟩

private theorem Step.bound {P : ℚ → Prop} {b : Block} {m t : Mem} {c d : ℕ}
    (h : Step P b m c t) (hle : c ≤ d) : Step P b m d t := by
  obtain ⟨k,hk,hr⟩ := h
  exact ⟨k,hk.trans hle,hr⟩

private theorem Step.safe {P : ℚ → Prop} {b : Block} {m t : Mem} {c : ℕ}
    (h : Step P b m c t) : t.AllData P := by
  obtain ⟨_,_,r⟩ := h
  exact r.safe_end

private theorem exactStep {P : ℚ → Prop} {b : Block} {m t : Mem} {c : ℕ} (h : E P b m c t) :
    Step P b m c t := ⟨c,le_rfl,h⟩

private theorem copyOp {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (d r : ℕ) :
    E P (.op (.copy d r)) m 1 (m.putData d (m.data r)) :=
  Eval.op_copy m d r h (h.putData d (h r))

private theorem loadOp {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (d r : ℕ) :
    E P (.op (.load d r)) m 1 (m.putData d (m.data (m.index r))) :=
  Eval.op_load m d r h (h.putData d (h (m.index r)))

private theorem constOp {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (d : ℕ) (x : ℚ) (hx : P x) :
    E P (.op (.const d x)) m 1 (m.putData d x) := Eval.op_const m d x h (h.putData d hx)

private theorem addrCopyOp {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (d r : ℕ) :
    E P (.op (.addrCopy d r)) m 1 (m.putIndex d (m.index r)) := Eval.op_addrCopy m d r h h

private theorem advance_eval {P : ℚ → Prop} (m : Mem) (safe : m.AllData P) (p s : ℕ) :
    E P (advance p s) m s (m.putIndex p (m.index p + s)) := by
  induction s generalizing m with
  | zero => simpa [advance, Block.straight, Memory.putIndex] using Eval.skip safe
  | succ s ih =>
      let u := m.putIndex p (m.index p + 1)
      have e := Eval.op_incr m p p safe (show u.AllData P from safe)
      have r := e.seq (ih u safe)
      simpa [advance, List.replicate_succ, Block.straight, u, Memory.putIndex, Function.update_idem, Nat.add_assoc,
        Nat.add_comm 1 s, Nat.one_add] using r

private theorem branch_eval {P : ℚ → Prop} {yes no : Block} {m t : Mem} {k : ℕ} (a b : ℕ)
    (h : Step P (if m.data a < m.data b then yes else no) m k t) :
    Step P (.branch (.scalarLT a b) yes no) m (k+2) t := by
  by_cases hh : m.data a < m.data b
  · rw [if_pos hh] at h
    obtain ⟨l,hl,r⟩ := h
    exact ⟨1+l+1, by omega, Eval.branchTrue (by simp [Cond.test, hh]) r⟩
  · rw [if_neg hh] at h
    obtain ⟨l,hl,r⟩ := h
    exact ⟨1+l, by omega, Eval.branchFalse (by simp [Cond.test, hh]) r⟩

private theorem lex_eval {P : ℚ → Prop} {yes no : Block} {m t : Mem} {k : ℕ} (a b c d : ℕ)
    (h : Step P (if ReadKey m a b < ReadKey m c d then yes else no) m k t) :
    Step P (lexBranch a b c d yes no) m (k+4) t := by
  unfold lexBranch
  by_cases h₁ : m.data a < m.data c
  · have hy : ReadKey m a b < ReadKey m c d := Prod.Lex.toLex_lt_toLex.mpr (.inl h₁)
    rw [if_pos hy] at h
    obtain ⟨l,hl,r⟩ := h
    exact ⟨1+l+1, by omega, Eval.branchTrue (by simp [Cond.test,h₁]) r⟩
  · by_cases h₂ : m.data c < m.data a
    · have hn : ¬ ReadKey m a b < ReadKey m c d :=
        not_lt_of_ge (Prod.Lex.toLex_lt_toLex.mpr (.inl h₂)).le
      rw [if_neg hn] at h
      obtain ⟨l,hl,r⟩ := h
      refine ⟨1+(1+l+1), by omega, Eval.branchFalse (by simp [Cond.test,h₁]) ?_⟩
      exact Eval.branchTrue (by simp [Cond.test,h₂]) r
    · have eq : m.data a = m.data c := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
      have he : ReadKey m a b < ReadKey m c d ↔ m.data b < m.data d := by
        simp [ReadKey, Prod.Lex.toLex_lt_toLex, eq]
      rw [if_congr he rfl rfl] at h
      obtain ⟨l,hl,r⟩ := branch_eval b d h
      refine ⟨1+(1+l), by omega, Eval.branchFalse (by simp [Cond.test,h₁]) ?_⟩
      exact Eval.branchFalse (by simp [Cond.test,h₂]) r

private theorem kept_ne {a k : ℕ} (h : Kept a) (hk : k % 2 = 0 ∧ k < 26) : a ≠ k := by
  rintro rfl
  unfold Kept at h
  omega

private theorem frame_refl (m : Mem) : Frame m m := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem frame_trans {a b c : Mem} (h : Frame a b) (g : Frame b c) : Frame a c :=
  ⟨fun j hj => (g.1 j hj).trans (h.1 j hj), fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

private theorem frame_data {a : Mem} {r : ℕ} (x : ℚ) (h : r % 2 = 0 ∧ r < 26) :
    Frame a (a.putData r x) :=
  ⟨fun j hj => Function.update_of_ne (kept_ne hj h) _ _, fun _ _ => rfl⟩

private theorem frame_index {a : Mem} {r : ℕ} (x : ℕ) (h : r % 2 = 0 ∧ r < 26) :
    Frame a (a.putIndex r x) :=
  ⟨fun _ _ => rfl, fun j hj => Function.update_of_ne (kept_ne hj h) _ _⟩

private theorem copy_key_eval {P : ℚ → Prop} {m : Mem} {a b c d : ℕ}
    (hm : m.AllData P) (hab : a ≠ b) (hda : d ≠ a)
    (ha : a % 2 = 0 ∧ a < 26) (hb : b % 2 = 0 ∧ b < 26) :
    ∃ t, Step P (copyKey a b c d) m 2 t ∧ ReadKey t a b = ReadKey m c d ∧
      t.index = m.index ∧ Frame m t ∧ (∀ j, j ≠ a → j ≠ b → t.data j = m.data j) := by
  let u := m.putData a (m.data c)
  let t := u.putData b (u.data d)
  have h₁ := copyOp hm a c
  have h₂ := copyOp h₁.safe_end b d
  refine ⟨t, exactStep ?_, ?_, rfl, frame_trans (frame_data _ ha) (frame_data _ hb), ?_⟩
  · simpa [copyKey, Block.straight] using h₁.seq (h₂.seq (Eval.skip h₂.safe_end))
  · simp [ReadKey, t, u, Memory.putData, Function.update_of_ne hab, Function.update_of_ne hda]

  · intro j hj hj2; simp [t,u,Memory.putData,hj,hj2]

private def ScanKeep (a : ℕ) : Prop := a ≠ 8 ∧ a ≠ 10 ∧ a ≠ 12 ∧ a ≠ 14
private def ScanFrame (m t : Mem) : Prop :=
  (∀ a, ScanKeep a → t.data a = m.data a) ∧ (∀ a, ScanKeep a → t.index a = m.index a)

private theorem scan_keep {a : ℕ} (h : Kept a) : ScanKeep a := by
  unfold Kept at h
  unfold ScanKeep
  omega

private theorem ScanFrame.frame {a b : Mem} (h : ScanFrame a b) : Frame a b :=
  ⟨fun j hj => h.1 j (scan_keep hj), fun j hj => h.2 j (scan_keep hj)⟩

private theorem ScanFrame.trans {a b c : Mem} (h : ScanFrame a b) (g : ScanFrame b c) : ScanFrame a c :=
  ⟨fun j hj => (g.1 j hj).trans (h.1 j hj), fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

private def loaded (m : Mem) : Mem :=
  let a := m.putData 8 (m.data (m.index 10))
  let b := a.putData 10 (a.data (a.index 12))
  b.putData 12 (b.data (b.index 14))

private theorem loaded_eval {P : ℚ → Prop} {m : Mem} (h : m.AllData P) :
    E P (.straight [.load 8 10, .load 10 12, .load 12 14]) m 3 (loaded m) := by
  have h₁ := loadOp h 8 10
  have h₂ := loadOp h₁.safe_end 10 12
  have h₃ := loadOp h₂.safe_end 12 14
  simpa [loaded, Block.straight, Memory.putData, Function.update_of_ne] using
    h₁.seq (h₂.seq (h₃.seq (Eval.skip h₃.safe_end)))

private def moved (m : Mem) (s : ℕ) : Mem :=
  ((m.putIndex 10 (m.index 10+s)).putIndex 12 (m.index 12+s)).putIndex 14 (m.index 14+s)

private theorem moved_eval {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (s : ℕ) :
    E P (.seq (advance 10 s) (.seq (advance 12 s) (advance 14 s))) m (s+(s+s)) (moved m s) := by
  have h₁ := advance_eval m h 10 s
  have h₂ := advance_eval _ h₁.safe_end 12 s
  have h₃ := advance_eval _ h₂.safe_end 14 s
  simpa [moved, Memory.putIndex] using h₁.seq (h₂.seq h₃)

private def scannedTerm (m : Mem) : ℚ :=
  if ReadKey m 4 6 < ReadKey (loaded m) 8 10 then 0 else (loaded m).data 12

private theorem inner_eval {P : ℚ → Prop} {m : Mem} (s : ℕ) (h : m.AllData P)
    (hadd : P (m.data 14 + scannedTerm m)) :
    ∃ t, Step P (inner s) m (8+3*s) t ∧ ScanFrame m t ∧
      t.data 14 = m.data 14 + scannedTerm m ∧
      t.index 10 = m.index 10 + s ∧ t.index 12 = m.index 12 + s ∧
      t.index 14 = m.index 14 + s ∧ t.index 8 = m.index 8 := by
  have load := loaded_eval h
  let u := loaded m
  have hu : u.AllData P := load.safe_end
  have hc : ReadKey u 4 6 = ReadKey m 4 6 := by simp [u, loaded, ReadKey, Memory.putData]
  have hs : u.data 14 = m.data 14 := by simp [u, loaded, Memory.putData]
  let v := if ReadKey u 4 6 < ReadKey u 8 10 then u else u.putData 14 (u.data 14 + u.data 12)
  have hv : Step P (if ReadKey u 4 6 < ReadKey u 8 10 then .skip else .op (.add 14 14 12)) u 1 v := by
    by_cases ht : ReadKey u 4 6 < ReadKey u 8 10
    · simp only [v, if_pos ht]
      exact (exactStep (Eval.skip hu)).bound (by omega)
    · simp only [v, if_neg ht]
      apply exactStep (Eval.op_add u 14 14 12 hu (hu.putData 14 ?_))
      have hcond : ¬ ReadKey m 4 6 < ReadKey (loaded m) 8 10 := by rw [← hc]; exact ht
      rw [scannedTerm, if_neg hcond, ← hs] at hadd
      exact hadd
  have lex := lex_eval 4 6 8 10 hv
  let t := moved v s
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((exactStep load).seq (lex.seq (exactStep (moved_eval lex.safe s)))).bound (by omega)
  · constructor <;> intro a ha <;> rcases ha with ⟨h₈,h₁₀,h₁₂,h₁₄⟩ <;>
      by_cases ht : ReadKey u 4 6 < ReadKey u 8 10 <;>
      simp only [t, moved, v, ht, if_true, if_false] <;>
      simp [u, loaded, Memory.putData, Memory.putIndex, h₈,h₁₀,h₁₂,h₁₄]
  · rw [scannedTerm, ← hc]
    change t.data 14 = m.data 14 + (if ReadKey u 4 6 < ReadKey u 8 10 then 0 else u.data 12)
    by_cases ht : ReadKey u 4 6 < ReadKey u 8 10 <;>
      simp [t, moved, v, Memory.putData, Memory.putIndex, hs, ht]
  all_goals
    by_cases ht : ReadKey u 4 6 < ReadKey u 8 10 <;>
      simp only [t, moved, v, ht, if_true, if_false] <;>
      simp [u, loaded, Memory.putData, Memory.putIndex]

private def scanStart (m : Mem) : Mem :=
  (((m.putData 14 0).putIndex 10 (m.index 52)).putIndex 12 (m.index 54)).putIndex 14 (m.index 56)

private theorem scan_start {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (hz : P 0) :
    E P (.straight [.const 14 0, .addrCopy 10 52, .addrCopy 12 54, .addrCopy 14 56]) m 4
      (scanStart m) := by
  have h₁ := constOp h 14 0 hz
  have h₂ := addrCopyOp h₁.safe_end 10 52
  have h₃ := addrCopyOp h₂.safe_end 12 54
  have h₄ := addrCopyOp h₃.safe_end 14 56
  simpa [scanStart, Block.straight, Memory.putData, Memory.putIndex] using
    h₁.seq (h₂.seq (h₃.seq (h₄.seq (Eval.skip h₄.safe_end))))

private theorem scan_eval {P : ℚ → Prop} {m u : Mem} {s : ℕ} (layout : Layout s m)
    (frame : Frame m u) (hu : u.AllData P) (hz : P 0) (x : Key)
    (hx : ReadKey u 4 6 = x) (hP : ∀ j ≤ m.index 50, P (total s m x j)) :
    ∃ t, Step P (scan s) u (scanCost s (m.index 50)) t ∧ ScanFrame u t ∧
      t.data 14 = total s m x (m.index 50) := by
  let I (j : ℕ) (t : Mem) := t.AllData P ∧ ScanFrame u t ∧ t.index 8 = j ∧
    t.index 10 = cell s m 52 j ∧ t.index 12 = cell s m 54 j ∧ t.index 14 = cell s m 56 j ∧
    t.data 14 = total s m x j
  have start := scan_start hu hz
  let w := scanStart u
  have hinit : I 0 (w.putIndex 8 0) := by
    refine ⟨start.safe_end, ⟨?_,?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases ha with ⟨h₈,h₁₀,h₁₂,h₁₄⟩
      simp [w, scanStart, Memory.putData, Memory.putIndex, h₁₄]
    · intro a ha
      rcases ha with ⟨h₈,h₁₀,h₁₂,h₁₄⟩
      simp [w, scanStart, Memory.putData, Memory.putIndex, h₈,h₁₀,h₁₂,h₁₄]
    · simp [w, scanStart, Memory.putIndex]
    all_goals simp [w, scanStart, Memory.putData, Memory.putIndex, cell, total,
      frame.2 52 (Or.inr (by decide)), frame.2 54 (Or.inr (by decide)),
      frame.2 56 (Or.inr (by decide))]
  have hInv : ∀ j t, I j t → t.AllData P ∧ t.index 8 = j ∧ t.index 50 = m.index 50 := by
    intro j t ht
    exact ⟨ht.1, ht.2.2.1, ((ht.2.1.frame).2 50 (Or.inr (by decide))).trans
      (frame.2 50 (Or.inr (by decide)))⟩
  have hb : ∀ j < m.index 50, ∀ t, I j t → ∃ v k, k ≤ 8+3*s ∧ E P (inner s) t k v ∧
      I (j+1) (v.putIndex 8 (v.index 8+1)) := by
    intro j hj t ht
    obtain ⟨hs,hf,hi,h₁,h₂,h₃,hSum⟩ := ht
    have all := frame_trans frame hf.frame
    have hk : ReadKey (loaded t) 8 10 = key s m j := by
      simp [loaded, ReadKey, key, Memory.putData, h₁,h₂,
        all.1 _ (layout.values j hj), all.1 _ (layout.marks j hj),
        kept_ne (layout.marks j hj) (by decide : 8 % 2 = 0 ∧ 8 < 26)]
    have hc : ReadKey t 4 6 = x := by
      simpa [ReadKey, hf.1 4 (by simp [ScanKeep] : ScanKeep 4), hf.1 6 (by simp [ScanKeep] : ScanKeep 6)] using hx
    have hw : (loaded t).data 12 = weight s m j := by
      simp [loaded, Memory.putData, h₁,h₂,h₃, weight, all.1 _ (layout.weights j hj),
        kept_ne (layout.weights j hj) (by decide : 8 % 2 = 0 ∧ 8 < 26),
        kept_ne (layout.weights j hj) (by decide : 10 % 2 = 0 ∧ 10 < 26)]
    have hnext : t.data 14 + scannedTerm t = total s m x (j+1) := by
      rw [scannedTerm, hSum, hc, hk, hw, total, total, Finset.sum_range_succ]
      by_cases hq : key s m j ≤ x <;> simp [hq, not_lt_of_ge, not_le.mp]
    obtain ⟨v, ⟨k,hk',run⟩, hfv, hsum, ha, hb, hd, hctr⟩ := inner_eval s hs (by rw [hnext]; exact hP _ (by omega))
    have horig : v.index 8 = j := hctr.trans hi
    refine ⟨v,k,hk',run,run.safe_end, ⟨?_,?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hf.trans hfv).1
    · intro a ha
      rw [show (v.putIndex 8 (v.index 8+1)).index a = v.index a from Function.update_of_ne ha.1 _ _]
      exact (hf.trans hfv).2 a ha
    · simp [Memory.putIndex, horig]
    · simpa [Memory.putIndex, h₁, cell, Nat.mul_succ, Nat.add_assoc] using ha
    · simpa [Memory.putIndex, h₂, cell, Nat.mul_succ, Nat.add_assoc] using hb
    · simpa [Memory.putIndex, h₃, cell, Nat.mul_succ, Nat.add_assoc] using hd
    · exact hsum.trans hnext
  obtain ⟨t,k,hk,run,ht⟩ := Eval.forRange_invariant 8 50 (m.index 50) (8+3*s) I w
    start.safe_end hinit hInv hb
  have hcost : 4 + (m.index 50 * (8+3*s+3) + 2) ≤ scanCost s (m.index 50) := by
    have hm := Nat.mul_le_mul_left (m.index 50) (show 8+3*s+3 ≤ 14+3*s by omega)
    unfold scanCost
    omega
  exact ⟨t, ((exactStep start).seq ⟨k,hk,run⟩).bound hcost, ht.2.1, ht.2.2.2.2.2.2⟩

private def ProductFrame (m t : Mem) : Prop :=
  (∀ a, a ≠ 16 → t.data a = m.data a) ∧ (∀ a, a ≠ 16 → t.index a = m.index a)

private theorem ProductFrame.frame {a b : Mem} (h : ProductFrame a b) : Frame a b :=
  ⟨fun j hj => h.1 j (kept_ne hj (by decide)), fun j hj => h.2 j (kept_ne hj (by decide))⟩

private theorem product_eval {P : ℚ → Prop} {m u : Mem} {strict : Bool}
    (h : u.AllData P) (hframe : Frame m u) (h1 : P 1) (x : ℚ) (hx : u.data 14 = x)
    (hp : ∀ j ≤ power strict m, P (x ^ j)) (hf : P (score strict m x)) :
    ∃ t, Step P (product strict) u (productCost strict (m.index 58)) t ∧
      ProductFrame u t ∧ t.data 16 = score strict m x := by
  have hfac : u.data 50 = m.data 50 := hframe.1 _ (Or.inr (by decide))
  cases strict with
  | true =>
    have hEq : u.data 50 * u.data 14 = score true m x := by simp [hfac, hx, score, power]
    let t := u.putData 16 (u.data 50 * u.data 14)
    have run := Eval.op_mul u 16 50 14 h (h.putData 16 (by rw [hEq]; exact hf))
    exact ⟨t, exactStep run, ⟨fun _ hj => Function.update_of_ne hj _ _, fun _ _ => rfl⟩,
      by simpa [t, Memory.putData] using hEq⟩
  | false =>
    let v := u.putData 16 1
    let I (j : ℕ) (t : Mem) := t.AllData P ∧ ProductFrame u t ∧ t.index 16 = j ∧ t.data 16 = x ^ j
    have ev := constOp h 16 1 h1
    have hi : I 0 (v.putIndex 16 0) := by
      refine ⟨ev.safe_end, ⟨?_,?_⟩, ?_, ?_⟩
      · intro a ha; simp [v, Memory.putData, Memory.putIndex, ha]
      · intro a ha; simp [v, Memory.putData, Memory.putIndex, ha]
      · simp [v, Memory.putData, Memory.putIndex]
      · simp [v, Memory.putData, Memory.putIndex]
    have hsize : u.index 58 = m.index 58 := hframe.2 _ (Or.inr (by decide))
    have hInv : ∀ j t, I j t → t.AllData P ∧ t.index 16 = j ∧ t.index 58 = m.index 58 := by
      intro j t ht
      exact ⟨ht.1, ht.2.2.1, (ht.2.1.2 _ (by decide)).trans hsize⟩
    have hb : ∀ j < m.index 58, ∀ t, I j t →
        ∃ z, E P (.op (.mul 16 16 14)) t 1 z ∧ I (j+1) (z.putIndex 16 (z.index 16+1)) := by
      intro j hj t ht
      obtain ⟨hs,hf',hc,ha⟩ := ht
      have hEq : t.data 16 * t.data 14 = x ^ (j+1) := by
        rw [ha, hf'.1 14 (by decide), hx, pow_succ]
      have hP : P (t.data 16 * t.data 14) := by
        rw [hEq]; exact hp _ (by simp [power]; omega)
      let z := t.putData 16 (t.data 16 * t.data 14)
      have run := Eval.op_mul t 16 16 14 hs (hs.putData 16 hP)
      refine ⟨z, run, run.safe_end, ⟨?_,?_⟩, ?_, ?_⟩
      · intro a ha; simpa [z, Memory.putData, Memory.putIndex, ha] using hf'.1 a ha
      · intro a ha; simpa [z, Memory.putData, Memory.putIndex, ha] using hf'.2 a ha
      · simp [z, Memory.putData, Memory.putIndex, hc]
      · simpa [z, Memory.putData, Memory.putIndex] using hEq
    obtain ⟨t,run,ht⟩ := Eval.forRange_invariant_exact 16 58 (m.index 58) 1 I v
      ev.safe_end hi hInv hb
    have eq : t.data 50 * t.data 16 = score false m x := by
      rw [ht.2.1.1 50 (by decide), hfac, ht.2.2.2]
      rfl
    have hs : P (t.data 50 * t.data 16) := by rw [eq]; exact hf
    have last := Eval.op_mul t 16 50 16 ht.1 (ht.1.putData 16 hs)
    let z := t.putData 16 (t.data 50 * t.data 16)
    refine ⟨z, ?_, ⟨?_,?_⟩, ?_⟩
    · exact (exactStep (ev.seq (run.seq last))).bound (by simp [product, productCost]; omega)
    · intro a ha
      simpa [z, Memory.putData, ha] using ht.2.1.1 a ha
    · exact ht.2.1.2
    · simpa [z, Memory.putData] using eq

private theorem update_eval {P : ℚ → Prop} {m : Mem} (strict : Bool) (hm : m.AllData P)
    (h1 : m.data 18 = 1) :
    ∃ t, Step P (update strict) m 8 t ∧ t.index = m.index ∧ Frame m t ∧ t.data 18 = m.data 18 ∧
      ReadKey t 0 2 = (if (if strict then 1 < m.data 16 else 1 ≤ m.data 16)
        then min (ReadKey m 0 2) (ReadKey m 4 6) else ReadKey m 0 2) := by
  let b := lexBranch 4 6 0 2 (copyKey 0 2 4 6) .skip
  have improve : ∃ t, Step P b m 6 t ∧ t.index = m.index ∧ Frame m t ∧ t.data 18 = m.data 18 ∧
      ReadKey t 0 2 = min (ReadKey m 0 2) (ReadKey m 4 6) := by
    by_cases h : ReadKey m 4 6 < ReadKey m 0 2
    · obtain ⟨t, hr, hkey, hi, hf, hkeep⟩ := copy_key_eval (m := m) (a := 0) (b := 2)
        (c := 4) (d := 6) hm (by decide) (by decide) (by decide) (by decide)
      have hstep : Step P (if ReadKey m 4 6 < ReadKey m 0 2 then
          copyKey 0 2 4 6 else .skip) m 2 t := by rw [if_pos h]; exact hr
      have hh := lex_eval 4 6 0 2 hstep
      exact ⟨t, hh, hi, hf, hkeep 18 (by decide) (by decide), hkey.trans (min_eq_right h.le).symm⟩
    · have hstep : Step P (if ReadKey m 4 6 < ReadKey m 0 2 then
          copyKey 0 2 4 6 else .skip) m 2 m := by
        rw [if_neg h]; exact (exactStep (Eval.skip hm)).bound (by decide)
      exact ⟨m, lex_eval 4 6 0 2 hstep, rfl, frame_refl m, rfl, (min_eq_left (le_of_not_gt h)).symm⟩
  have stay : Step P .skip m 6 m := (exactStep (Eval.skip hm)).bound (by decide)
  cases strict
  · by_cases h : m.data 16 < 1
    · have h' : m.data 16 < m.data 18 := by simpa [h1] using h
      refine ⟨m, ?_, rfl, frame_refl m, rfl, by simp [not_le_of_gt h]⟩
      exact branch_eval 16 18 (by simpa [if_pos h'] using stay)
    · have h' : ¬ m.data 16 < m.data 18 := by simpa [h1] using h
      obtain ⟨t,hr,hi,hf,hc,hk⟩ := improve
      refine ⟨t, ?_, hi, hf, hc, by simpa [le_of_not_gt h] using hk⟩
      exact branch_eval 16 18 (by simpa [if_neg h'] using hr)
  · by_cases h : 1 < m.data 16
    · have h' : m.data 18 < m.data 16 := by simpa [h1] using h
      obtain ⟨t,hr,hi,hf,hc,hk⟩ := improve
      refine ⟨t, ?_, hi, hf, hc, by simpa [h] using hk⟩
      exact branch_eval 18 16 (by simpa [if_pos h'] using hr)
    · have h' : ¬ m.data 18 < m.data 16 := by simpa [h1] using h
      refine ⟨m, ?_, rfl, frame_refl m, rfl, by simp [h]⟩
      exact branch_eval 18 16 (by simpa [if_neg h'] using stay)

private def OuterAt (P : ℚ → Prop) (s : ℕ) (strict : Bool) (m : Mem) (j : ℕ) (t : Mem) : Prop :=
  t.AllData P ∧ Frame m t ∧ t.index 2 = j ∧ t.index 4 = cell s m 52 j ∧
    t.index 6 = cell s m 54 j ∧ t.data 18 = 1 ∧ ReadKey t 0 2 = best s strict m j

private theorem outer_eval {P : ℚ → Prop} {s : ℕ} {strict : Bool} {m : Mem}
    (layout : Layout s m) (safe : Safe P s strict m) {j : ℕ} (hj : j < m.index 50)
    {t : Mem} (state : OuterAt P s strict m j t) :
    ∃ z k, k ≤ 17 + 2*s + scanCost s (m.index 50) + productCost strict (m.index 58) ∧
      E P (outer s strict) t k z ∧ OuterAt P s strict m (j+1) (z.putIndex 2 (z.index 2+1)) := by
  obtain ⟨ht,frame,hj',h₁,h₂,unit,best_eq⟩ := state
  let a := t.data (t.index 4)
  let t₁ := t.putData 4 a
  let b := t₁.data (t₁.index 6)
  let u := t₁.putData 6 b
  have first := loadOp ht 4 4
  have second := loadOp first.safe_end 6 6
  have loads : E P (.straight [.load 4 4, .load 6 6]) t 2 u := by
    simpa [Block.straight, u, t₁, a, b, Memory.putData] using
      first.seq (second.seq (Eval.skip second.safe_end))
  have fu : Frame m u := frame_trans frame (frame_trans (frame_data a (by decide)) (frame_data b (by decide)))
  have hu : ReadKey u 4 6 = key s m j := by
    simp [ReadKey, key, u, t₁, Memory.putData, a, b, h₁,h₂,
      frame.1 _ (layout.values j hj), frame.1 _ (layout.marks j hj),
      kept_ne (layout.marks j hj) (by decide : 4 % 2 = 0 ∧ 4 < 26)]
  obtain ⟨v, scanRun, scanKeep, htotal⟩ := scan_eval layout fu loads.safe_end safe.zero _ hu (safe.sums _ hj)
  let x := total s m (key s m j) (m.index 50)
  have fv := frame_trans fu scanKeep.frame
  obtain ⟨w, productRun, productKeep, hscore⟩ := product_eval scanRun.safe fv safe.one x htotal
    (safe.powers _ hj) (safe.scores _ hj)
  have fvu (r : ℕ) (hr1 : ScanKeep r) (hr2 : r ≠ 16) : w.data r = u.data r :=
    (productKeep.1 r hr2).trans (scanKeep.1 r hr1)
  have hunit : w.data 18 = 1 := by
    rw [fvu 18 (by simp [ScanKeep]) (by decide)]
    simpa [u,t₁,Memory.putData] using unit
  obtain ⟨y, upd, hi, fy, hunitY, hy⟩ := update_eval strict productRun.safe hunit
  have hb : ReadKey y 0 2 = best s strict m (j+1) := by
    have k1 : ReadKey w 0 2 = best s strict m j := by
      simpa [ReadKey, fvu 0 (by simp [ScanKeep]) (by decide), fvu 2 (by simp [ScanKeep]) (by decide),
        u,t₁,Memory.putData] using best_eq
    have k2 : ReadKey w 4 6 = key s m j := by
      simpa [ReadKey, fvu 4 (by simp [ScanKeep]) (by decide), fvu 6 (by simp [ScanKeep]) (by decide)] using hu
    rw [hy, k1, k2, hscore]
    rfl
  have unitY : y.data 18 = 1 := hunitY.trans hunit
  let z₁ := y.putIndex 4 (y.index 4+s)
  let z := z₁.putIndex 6 (y.index 6+s)
  have adv₁ := advance_eval y upd.safe 4 s
  have adv₂ := advance_eval z₁ adv₁.safe_end 6 s
  have adv : E P (.seq (advance 4 s) (advance 6 s)) y (s+s) z := by
    simpa [z,z₁, Memory.putIndex] using adv₁.seq adv₂
  have all := (exactStep loads).seq (scanRun.seq (productRun.seq (upd.seq (exactStep adv))))
  obtain ⟨k,hk,run⟩ := all
  have hf : Frame m z := frame_trans fv (frame_trans productKeep.frame
    (frame_trans fy (frame_trans (frame_index (y.index 4+s) (by decide : 4 % 2 = 0 ∧ 4 < 26))
      (frame_index (y.index 6+s) (by decide : 6 % 2 = 0 ∧ 6 < 26)))))
  have idx (r : ℕ) (hp : ScanKeep r) (hn : r ≠ 16) : y.index r = t.index r := by
    rw [hi, productKeep.2 r hn, scanKeep.2 r hp]
    rfl
  refine ⟨z,k,by omega,run, run.safe_end, frame_trans hf (frame_index _ (by decide : 2 % 2 = 0 ∧ 2 < 26)),
    ?_, ?_, ?_, unitY, hb⟩
  · simp [z,z₁,Memory.putIndex, idx 2 (by simp [ScanKeep]) (by decide), hj']
  · simp only [z,z₁,Memory.putIndex, Function.update_of_ne (by decide : 4 ≠ 2),
      Function.update_of_ne (by decide : 4 ≠ 6), Function.update_self]
    rw [idx 4 (by simp [ScanKeep]) (by decide), h₁, cell, cell, Nat.mul_succ, Nat.add_assoc]
  · simp only [z,z₁,Memory.putIndex, Function.update_of_ne (by decide : 6 ≠ 2), Function.update_self]
    rw [idx 6 (by simp [ScanKeep]) (by decide), h₂, cell, cell, Nat.mul_succ, Nat.add_assoc]

private theorem clip_eval {P : ℚ → Prop} {m : Mem} (hm : m.AllData P)
    (hbound : ReadKey m 0 2 ≤ ReadKey m 56 58) :
    ∃ t, Step P clip m 10 t ∧ Frame m t ∧ ReadKey t 0 2 =
      min (ReadKey m 56 58) (max (ReadKey m 52 54) (ReadKey m 0 2)) := by
  let lower := ReadKey m 52 54
  let upper := ReadKey m 56 58
  let x := ReadKey m 0 2
  let b := lexBranch 0 2 52 54 (copyKey 0 2 52 54) .skip
  by_cases h : upper < lower
  · obtain ⟨t, hr, hv, _, hf, _⟩ := copy_key_eval (a := 0) (b := 2) (c := 56) (d := 58)
      hm (by decide) (by decide) (by decide) (by decide)
    have hstep : Step P (if upper < lower then copyKey 0 2 56 58 else b) m 6 t := by
      rw [if_pos h]; exact hr.bound (by decide)
    exact ⟨t, lex_eval 56 58 52 54 hstep, hf,
      hv.trans (min_eq_left (h.le.trans (le_max_left _ _))).symm⟩
  · have hw : max lower x ≤ upper := max_le (le_of_not_gt h) hbound
    have run : ∃ t, Step P b m 6 t ∧ Frame m t ∧ ReadKey t 0 2 = max lower x := by
      by_cases hb : x < lower
      · obtain ⟨t,hr,hv,_,hf,_⟩ := copy_key_eval (a := 0) (b := 2) (c := 52) (d := 54)
          hm (by decide) (by decide) (by decide) (by decide)
        have he : Step P (if x < lower then copyKey 0 2 52 54 else .skip) m 2 t := by
          rw [if_pos hb]; exact hr
        exact ⟨t, lex_eval 0 2 52 54 he, hf, hv.trans (max_eq_left hb.le).symm⟩
      · have he : Step P (if x < lower then copyKey 0 2 52 54 else .skip) m 2 m := by
          rw [if_neg hb]; exact (exactStep (Eval.skip hm)).bound (by decide)
        exact ⟨m, lex_eval 0 2 52 54 he, frame_refl m, (max_eq_right (le_of_not_gt hb)).symm⟩
    obtain ⟨t,hr,hf,he⟩ := run
    have hstep : Step P (if upper < lower then copyKey 0 2 56 58 else b) m 6 t := by
      rw [if_neg h]; exact hr
    exact ⟨t, lex_eval 56 58 52 54 hstep, hf, he.trans (min_eq_right hw).symm⟩

private def rowStart (m : Mem) : Mem :=
  ((((m.putData 0 (m.data 56)).putData 2 (m.data 58)).putData 18 1).putIndex 4 (m.index 52)).putIndex 6
    (m.index 54)

private theorem row_start {P : ℚ → Prop} {m : Mem} (h : m.AllData P) (ho : P 1) :
    E P (.straight [.copy 0 56, .copy 2 58, .const 18 1, .addrCopy 4 52, .addrCopy 6 54]) m 5
      (rowStart m) := by
  have h₁ := copyOp h 0 56
  have h₂ := copyOp h₁.safe_end 2 58
  have h₃ := constOp h₂.safe_end 18 1 ho
  have h₄ := addrCopyOp h₃.safe_end 4 52
  have h₅ := addrCopyOp h₄.safe_end 6 54
  simpa [rowStart, Block.straight, Memory.putData, Memory.putIndex] using
    h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (Eval.skip h₅.safe_end)))))

private theorem best_le (s : ℕ) (strict : Bool) (m : Mem) (j : ℕ) :
    best s strict m j ≤ ReadKey m 56 58 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [best]
    split
    · exact (min_le_left _ _).trans ih
    · exact ih

instance (s : ℕ) (strict : Bool) : Callable.Fragment.FixedAccess (fragment s strict) := by
  unfold fragment
  infer_instance

variable {P : ℚ → Prop} {m : Mem} {s : ℕ} {strict : Bool}

theorem row_correct (layout : Layout s m) (safe : Safe P s strict m) :
    ∃ t, (fragment s strict).Run P m (cost s (m.index 50) (m.index 58) strict) t ∧
      ReadKey t 0 2 = result s strict m ∧ Frame m t := by
  let w := rowStart m
  have start := row_start safe.input safe.one
  have hi : OuterAt P s strict m 0 (w.putIndex 2 0) := by
    refine ⟨start.safe_end, ⟨?_,?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp [w, rowStart, Memory.putData, Memory.putIndex, kept_ne ha (by decide : 0 % 2 = 0 ∧ 0 < 26),
        kept_ne ha (by decide : 2 % 2 = 0 ∧ 2 < 26), kept_ne ha (by decide : 18 % 2 = 0 ∧ 18 < 26)]
    · intro a ha
      simp [w, rowStart, Memory.putData, Memory.putIndex, kept_ne ha (by decide : 2 % 2 = 0 ∧ 2 < 26),
        kept_ne ha (by decide : 4 % 2 = 0 ∧ 4 < 26), kept_ne ha (by decide : 6 % 2 = 0 ∧ 6 < 26)]
    all_goals simp [w, rowStart, Memory.putData, Memory.putIndex, ReadKey, best, cell]
  have hInv : ∀ j t, OuterAt P s strict m j t → t.AllData P ∧ t.index 2 = j ∧
      t.index 50 = m.index 50 := by
    intro j t ht
    exact ⟨ht.1, ht.2.2.1, ht.2.1.2 50 (Or.inr (by decide))⟩
  let B := 17 + 2*s + scanCost s (m.index 50) + productCost strict (m.index 58)
  obtain ⟨t,k,hk,run,ht⟩ := Eval.forRange_invariant 2 50 (m.index 50) B (OuterAt P s strict m) w
    start.safe_end hi hInv (fun _ hj _ ht => outer_eval layout safe hj ht)
  obtain ⟨hs,hf,_,_,_,_,hv⟩ := ht
  have lower : ReadKey t 52 54 = ReadKey m 52 54 := by
    simp [ReadKey, hf.1 52 (Or.inr (by decide)), hf.1 54 (Or.inr (by decide))]
  have upper : ReadKey t 56 58 = ReadKey m 56 58 := by
    simp [ReadKey, hf.1 56 (Or.inr (by decide)), hf.1 58 (Or.inr (by decide))]
  obtain ⟨z, ⟨l,hl,last⟩, hz, hr⟩ := clip_eval hs (by rw [hv, upper]; exact best_le _ _ _ _)
  have hr' : ReadKey z 0 2 = result s strict m := by
    rw [hr, hv, lower, upper, result]
  have hcost : 5 + (k+l) ≤ cost s (m.index 50) (m.index 58) strict := by
    unfold cost
    have he : B+3 = 20 + 2*s + scanCost s (m.index 50) + productCost strict (m.index 58) := by
      dsimp [B]; omega
    rw [he] at hk
    omega
  exact ⟨z, (Callable.Fragment.Run.ofBlock (start.seq (run.seq last))).mono hcost, hr', frame_trans hf hz⟩

theorem cost_bound (s n e : ℕ) (strict : Bool) :
    cost s n e strict ≤ 25 + n * (30 + 5 * s + n * (14 + 3 * s) + 4 * e) := by
  unfold cost scanCost
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  cases strict <;> simp [productCost] <;> omega


def bundle (s : ℕ) (strict : Bool) (m : Mem) (S : Finset ℕ) : Prop :=
  accepts strict m (∑ j ∈ S, weight s m j)

instance (s : ℕ) (strict : Bool) (m : Mem) : DecidablePred (bundle s strict m) :=
  fun S => by unfold bundle; infer_instance

private theorem bundle_upward (s : ℕ) (strict : Bool) (m : Mem)
    (factor : 0 ≤ m.data 50) (weights : ∀ j < m.index 50, 0 ≤ weight s m j) :
    V5Cutoff.Upward (List.range (m.index 50)).toFinset (bundle s strict m) := by
  intro A B hab hb hA
  have hnon (j : ℕ) (hj : j ∈ B) : 0 ≤ weight s m j :=
    weights _ (List.mem_range.mp (List.mem_toFinset.mp (hb hj)))
  have ha : 0 ≤ ∑ j ∈ A, weight s m j := Finset.sum_nonneg (fun j hj => hnon j (hab hj))
  have hs : (∑ j ∈ A, weight s m j) ≤ ∑ j ∈ B, weight s m j :=
    Finset.sum_le_sum_of_subset_of_nonneg hab (fun j hj _ => hnon j hj)
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hs (power strict m)) factor
  cases strict
  · exact (show 1 ≤ score false m (∑ j ∈ A, weight s m j) from hA).trans hp
  · exact (show 1 < score true m (∑ j ∈ A, weight s m j) from hA).trans_le hp

private theorem best_le_iff (s : ℕ) (strict : Bool) (m : Mem) (k : ℕ) (x : Key) :
    best s strict m k ≤ x ↔ ReadKey m 56 58 ≤ x ∨
      ∃ j < k, accepts strict m (total s m (key s m j) (m.index 50)) ∧ key s m j ≤ x := by
  induction k with
  | zero => simp [best]
  | succ k ih =>
    simp only [best]
    by_cases h : accepts strict m (total s m (key s m k) (m.index 50))
    · rw [if_pos h, min_le_iff, ih]
      constructor
      · rintro ((hu | ⟨j,hj,ha,hl⟩) | hk)
        · exact .inl hu
        · exact .inr ⟨j, by omega, ha, hl⟩
        · exact .inr ⟨k, by omega, h, hk⟩
      · rintro (hu | ⟨j,hj,ha,hl⟩)
        · exact .inl (.inl hu)
        · by_cases he : j = k
          · exact .inr (he ▸ hl)
          · exact .inl (.inr ⟨j, by omega, ha, hl⟩)
    · rw [if_neg h, ih]
      constructor
      · rintro (hu | ⟨j,hj,ha,hl⟩)
        · exact .inl hu
        · exact .inr ⟨j, by omega, ha, hl⟩
      · rintro (hu | ⟨j,hj,ha,hl⟩)
        · exact .inl hu
        · have he : j ≠ k := fun eq => h (eq ▸ ha)
          exact .inr ⟨j, by omega, ha, hl⟩

private theorem search_le_iff (s : ℕ) (strict : Bool) (m : Mem)
    (factor : 0 ≤ m.data 50) (weights : ∀ j < m.index 50, 0 ≤ weight s m j) (x : Key) :
    V5Cutoff.search (List.range (m.index 50)) (bundle s strict m) (fun j => ↑(key s m j)) ≤
        ((↑x : WithBot Key) : V5Cutoff.Extended Key) ↔
      ∃ j < m.index 50, accepts strict m (total s m (key s m j) (m.index 50)) ∧ key s m j ≤ x := by
  let E := (List.range (m.index 50)).toFinset
  let S (j : ℕ) := (Finset.range (m.index 50)).filter (fun i => key s m i ≤ key s m j)
  have hmem (i : ℕ) : i ∈ E ↔ i < m.index 50 := by simp [E]
  have hsub (j : ℕ) : S j ⊆ E := fun i hi => (hmem i).mpr (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hS (j : ℕ) : bundle s strict m (S j) ↔
      accepts strict m (total s m (key s m j) (m.index 50)) := by
    dsimp only [bundle, S, total]
    rw [Finset.sum_filter]
  have hup := bundle_upward s strict m factor weights
  rw [V5Cutoff.search_le_coe_iff _ _ _ hup]
  constructor
  · rintro ⟨A,hs,hn,hp,hk⟩
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' hn (key s m)
    have hinc : A ⊆ S j := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hmem i).mp (hs hi)), ?_⟩
      rw [← he]
      exact Finset.le_sup' (key s m) hi
    exact ⟨j, (hmem j).mp (hs hj), (hS j).mp (hup hinc (hsub j) hp), WithBot.coe_le_coe.mp (hk j hj)⟩
  · rintro ⟨j,hj,hp,hk⟩
    refine ⟨S j, hsub j, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, le_rfl⟩⟩,
      (hS j).mpr hp, ?_⟩
    intro i hi
    exact WithBot.coe_le_coe.mpr ((Finset.mem_filter.mp hi).2.trans hk)

private def embed (x : Key) : V5Cutoff.Extended Key := ↑(↑x : WithBot Key)

private theorem embed_le (a b : Key) : embed a ≤ embed b ↔ a ≤ b := by
  simp [embed]

private theorem embed_min (a b : Key) : embed (min a b) = min (embed a) (embed b) :=
  Monotone.map_min (fun _ _ h => (embed_le _ _).mpr h)

private theorem embed_max (a b : Key) : embed (max a b) = max (embed a) (embed b) :=
  Monotone.map_max (fun _ _ h => (embed_le _ _).mpr h)

theorem cutoff_agreement (s : ℕ) (strict : Bool) (m : Mem)
    (factor : 0 ≤ m.data 50) (weights : ∀ j < m.index 50, 0 ≤ weight s m j) :
    (↑(↑(result s strict m) : WithBot Key) : V5Cutoff.Extended Key) =
      min (↑(↑(ReadKey m 56 58) : WithBot Key) : V5Cutoff.Extended Key)
        (max (↑(↑(ReadKey m 52 54) : WithBot Key) : V5Cutoff.Extended Key)
          (V5Cutoff.search (List.range (m.index 50)) (bundle s strict m) (fun j => ↑(key s m j)))) := by
  let U := embed (ReadKey m 56 58)
  let L := embed (ReadKey m 52 54)
  let y : V5Cutoff.Extended Key := V5Cutoff.search (List.range (m.index 50)) (bundle s strict m) (fun j => ↑(key s m j))
  let b := best s strict m (m.index 50)
  have hbound (x : Key) : b ≤ x ↔ U ≤ embed x ∨ y ≤ embed x := by
    rw [embed_le, best_le_iff]
    exact or_congr_right (search_le_iff s strict m factor weights x).symm
  have hbest : embed b = min U y := by
    refine le_antisymm (le_min ((embed_le _ _).mpr (best_le _ _ _ _)) ?_) ?_
    · unfold y V5Cutoff.search
      cases hs : V5Cutoff.select (List.range (m.index 50)) (bundle s strict m) (fun j => (↑(key s m j) : WithBot Key)) with
      | none => exact le_top
      | some j =>
        have hy : y = embed (key s m j) := by simp [y, V5Cutoff.search, hs, embed]
        exact (embed_le _ _).mpr ((hbound _).mpr (.inr hy.le))
    · exact min_le_iff.mpr ((hbound b).mp le_rfl)
  change embed (min (ReadKey m 56 58) (max (ReadKey m 52 54) b)) = min U (max L y)
  rw [embed_min, embed_max, hbest]
  rw [max_min_distrib_left, ← min_assoc, min_eq_left (le_max_right L U)]


def packMark (x : ℚ) (b : Bool) : Key := toLex (x, if b then 1 else 0)

def packLevel (floor : Key) (x : WithBot Key) : WithBot Key := ↑(x.unbotD floor)

theorem packMark_le_iff (x y : ℚ) (a b : Bool) :
    packMark x a ≤ packMark y b ↔ toLex (x, a) ≤ toLex (y, b) := by
  cases a <;> cases b <;> simp [packMark, Prod.Lex.toLex_le_toLex, Bool.le_iff_imp]

private theorem packLevel_le_iff (floor : Key) (x y : WithBot Key)
    (hx : ∀ z : Key, x = ↑z → floor < z) (hy : ∀ z : Key, y = ↑z → floor < z) :
    x ≤ y ↔ packLevel floor x ≤ packLevel floor y := by
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => simp
    | coe y => simp [packLevel, (hy _ rfl).le]
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot => simp [packLevel, not_le_of_gt (hx _ rfl)]
    | coe y => simp [packLevel]

theorem floor_agreement (goods : List ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (level : ℕ → WithBot Key) (floor lower upper : Key) (lowerFloor : floor ≤ lower)
    (separated : ∀ j (x : Key), level j = ↑x → floor < x) :
    let clamp (v : V5Cutoff.Extended Key) :=
      min (↑(↑upper : WithBot Key) : V5Cutoff.Extended Key)
        (max (↑(↑lower : WithBot Key) : V5Cutoff.Extended Key) v)
    clamp (V5Cutoff.search goods P (fun j => packLevel floor (level j))) =
      clamp (V5Cutoff.search goods P level) := by
  have hs := V5Cutoff.select_congr goods P level (fun j => packLevel floor (level j))
    (fun g _ j _ => packLevel_le_iff floor _ _ (separated g) (separated j))
  simp only [V5Cutoff.search, ← hs]
  cases V5Cutoff.select goods P level with
  | none => rfl
  | some j =>
    cases he : level j using WithBot.recBotCoe with
    | bot =>
      simp only [Option.elim_some, he, packLevel, WithBot.unbotD_bot, WithTop.coe_bot]
      change min (embed upper) (max (embed lower) (embed floor)) =
        min (embed upper) (max (embed lower) ⊥)
      rw [max_eq_left ((embed_le _ _).mpr lowerFloor), max_eq_left bot_le]
    | coe x => simp [packLevel, he]

theorem weak_original_iff (m : Mem) (x β : ℝ) (hx : 0 ≤ x) (hβ : 0 ≤ β)
    (he : m.index 58 ≠ 0) (factor : (m.data 50 : ℝ) = β ^ m.index 58) :
    1 ≤ (m.data 50 : ℝ) * x ^ m.index 58 ↔ 1 ≤ β * x := by
  rw [factor, ← mul_pow]
  exact one_le_pow_iff_of_nonneg (mul_nonneg hβ hx) he


def width (B n e : ℕ) : ℕ := 3 + 2 * (B + (B * (n+1) + n) * (e+1))

theorem scalar_safe (m : Mem) (s : ℕ) (strict : Bool) (B : ℕ)
    (input : m.AllData (fun q => ratBits q ≤ B))
    (weights : ∀ i < m.index 50, 0 ≤ weight s m i) :
    Safe (fun q => ratBits q ≤ width B (m.index 50) (m.index 58)) s strict m := by
  let n := m.index 50
  let e := m.index 58
  let S := B * (n+1) + n
  have sumH (x : Key) (j : ℕ) (hj : j ≤ n) : V5RamSize.Height S (total s m x j) := by
    unfold total
    refine V5RamSize.Height.mono (V5RamSize.height_sum_nonneg _ _ (L := B) ?_) ?_
    · intro i hi
      have hlt := (Finset.mem_range.mp hi).trans_le hj
      by_cases h : key s m i ≤ x
      · rw [ite_eq_left h]
        exact ⟨weights i hlt, V5RamSize.height_of_ratBits (input (cell s m 56 i))⟩
      · rw [ite_eq_right h]
        have h0 : V5RamSize.Height 0 (0 : ℚ) := by unfold V5RamSize.Height; decide
        exact ⟨le_rfl, h0.mono (Nat.zero_le _)⟩
    · simp only [Finset.card_range]
      exact Nat.add_le_add (Nat.mul_le_mul_left B (Nat.add_le_add_right hj 1)) hj
  have hexp : power strict m ≤ e+1 := by cases strict <;> simp [power,e]
  have hp (x : Key) (j : ℕ) (hj : j ≤ power strict m) :
      V5RamSize.Height (S * (e+1)) (total s m x n ^ j) :=
    (sumH x n le_rfl).pow_le (hj.trans hexp)
  have hB : B ≤ width B n e := by unfold width; omega
  have hlo : 3 ≤ width B n e := by unfold width; omega
  refine ⟨fun q => (input q).trans hB, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show ratBits (0 : ℚ) = 3 by decide).le.trans hlo
  · exact (show ratBits (1 : ℚ) = 3 by decide).le.trans hlo
  · intro i _ j hj
    apply (sumH (key s m i) j hj).ratBits.trans
    have hM : S ≤ S * (e+1) := by rw [Nat.mul_succ]; omega
    change 3 + 2*S ≤ 3 + 2 * (B + S * (e+1))
    omega
  · intro i _ j hj
    apply (hp (key s m i) j hj).ratBits.trans
    change 3 + 2 * (S * (e+1)) ≤ 3 + 2 * (B + S * (e+1))
    omega
  · intro i _
    have hfac := V5RamSize.height_of_ratBits (input 50)
    exact (hfac.mul (hp (key s m i) (power strict m) le_rfl)).ratBits


namespace Trace

open V5StrictRecorder (Recorded)
open V5ParametricBracketRAM (Slot)

def recorder : V5StrictRecorder.Ports := ⟨⟨18,19⟩,16,16⟩

def outer (stride : ℕ) : Block :=
  .seq (.straight [.load 4 4,.load 6 6]) <|
    .seq (scan stride) <| .seq (product true) <|
    .seq (V5StrictRecorder.tick recorder) <| .seq (update true)
      (.seq (advance 4 stride) (advance 6 stride))

def block (stride : ℕ) : Block :=
  .seq (.straight [.copy 0 56,.copy 2 58,.const 18 1,.addrCopy 4 52,.addrCopy 6 54])
    (.seq (.forRange 2 50 (outer stride)) clip)

def fragment (stride : ℕ) : Callable.Fragment := .ofBlock (block stride)

def totalScore (stride : ℕ) (m : Mem) (j : ℕ) : ℚ :=
  score true m (total stride m (key stride m j) (m.index 50))

def history (stride : ℕ) (m : Mem) (q : ℚ) (j : ℕ) : List ℚ :=
  (List.range j).filterMap fun i =>
    if 0 < totalScore stride m i then some (q / totalScore stride m i) else none

private theorem advance_data (p s : ℕ) :
    LocalDataFrame.block 20 (advance p s) = true := by
  induction s with
  | zero => rfl
  | succ n ih =>
    simpa only [advance, List.replicate_succ, Block.straight, LocalDataFrame.block,
      LocalDataFrame.instr, Bool.true_and] using ih

private theorem advance_idx (p s : ℕ) (hp : p < 16) :
    (advance p s).indexWritesBelow 16 = true := by
  induction s with
  | zero => rfl
  | succ n ih =>
    simpa [advance,List.replicate_succ, Block.straight, Block.indexWritesBelow, Instr.indexWritesBelow, hp] using ih

private theorem scan_frame (s : ℕ) :
    LocalDataFrame.block 20 (scan s) = true ∧ (scan s).indexWritesBelow 16 = true := by
  constructor
  · simp [scan, Block.forRange, inner, lexBranch, Block.straight, LocalDataFrame.block, LocalDataFrame.instr,
      advance_data]
  · simp [scan, Block.forRange, inner, lexBranch, Block.straight, Block.indexWritesBelow,
      Instr.indexWritesBelow, advance_idx _ _ (by decide : 10 < 16),
      advance_idx _ _ (by decide : 12 < 16),advance_idx _ _ (by decide : 14 < 16)]

private theorem move_record {a b : Mem} {slot : Option ℕ} {old : List ℚ}
    (d : b.data 24 = a.data 24) (i : b.index 16 = a.index 16) (j : b.index 24 = a.index 24)
    (keep : Recorded recorder slot old a) : Recorded recorder slot old b := by
  simpa only [Recorded,recorder,V5ParametricBracketRAM.Layout.captured,V5ParametricBracketRAM.Layout.found,
    show 18+6 = 24 by decide,show 19+5 = 24 by decide,d,i,j] using keep

private theorem recorder_frame {a b : Mem}
    (frame : V5ParametricProbe.Frame (V5StrictRecorder.dataWrites recorder)
      (V5StrictRecorder.indexWrites recorder) a b) : Frame a b := by
  constructor
  · intro r hr
    exact frame.1 r (kept_ne hr (by decide : 24%2 = 0 ∧ 24 < 26))
  · intro r hr
    exact frame.2 r (not_or_intro (kept_ne hr (by decide : 16%2 = 0 ∧ 16 < 26))
      (kept_ne hr (by decide : 24%2 = 0 ∧ 24 < 26)))

private theorem outer_run {W s : ℕ} {m : Mem} {q : ℚ} {slot : Option ℕ} {old : List ℚ}
    (layout : Layout s m) (safe : Safe (fun z => ratBits z ≤ W) s true m)
    (query : m.data 23 = q) (zeroI : m.index 26 = 0)
    (md : Slot recorder.bracket m slot) {j : ℕ} (hj : j < m.index 50) {t : Mem}
    (state : OuterAt (fun z => ratBits z ≤ W) s true m j t)
    (zero : t.data 20 = 0)
    (oldTape : Recorded recorder slot (old ++ history s m q j) t)
    (width : 0 < totalScore s m j → ratBits (q / totalScore s m j) ≤ W) :
    ∃ z k, k ≤ 27 + 2*s + scanCost s (m.index 50) + productCost true (m.index 58) ∧
      E (fun q => ratBits q ≤ W) (outer s) t k z ∧
      let next := z.putIndex 2 (z.index 2+1)
      OuterAt (fun q => ratBits q ≤ W) s true m (j+1) next ∧
        next.data 20 = 0 ∧ Recorded recorder slot (old ++ history s m q (j+1)) next := by
  let P := fun z : ℚ => ratBits z ≤ W
  obtain ⟨ht,frame,hj',h₁,h₂,unit,best_eq⟩ := state
  let a := t.data (t.index 4)
  let t₁ := t.putData 4 a
  let b := t₁.data (t₁.index 6)
  let u := t₁.putData 6 b
  have first := loadOp ht 4 4
  have second := loadOp first.safe_end 6 6
  have loads : E P (.straight [.load 4 4, .load 6 6]) t 2 u := by
    simpa [Block.straight,u,t₁,a,b,Memory.putData] using
      first.seq (second.seq (Eval.skip second.safe_end))
  have fu : Frame m u := frame_trans frame (frame_trans (frame_data a (by decide)) (frame_data b (by decide)))
  have hu : ReadKey u 4 6 = key s m j := by
    simp [ReadKey,key,u,t₁,Memory.putData,a,b,h₁,h₂,
      frame.1 _ (layout.values j hj), frame.1 _ (layout.marks j hj),
      kept_ne (layout.marks j hj) (by decide : 4 % 2 = 0 ∧ 4 < 26)]
  obtain ⟨v,scanRun,scanKeep,htotal⟩ := scan_eval layout fu loads.safe_end safe.zero _ hu (safe.sums _ hj)
  let x := total s m (key s m j) (m.index 50)
  have fv := frame_trans fu scanKeep.frame
  obtain ⟨w, productRun, productKeep, hscore⟩ := product_eval scanRun.safe fv safe.one x htotal
    (safe.powers _ hj) (safe.scores _ hj)
  obtain ⟨kScan, chargeScan, scans⟩ := scanRun
  obtain ⟨kProduct, chargeProduct, products⟩ := productRun
  have pre := loads.seq (scans.seq products)
  have preData (r : ℕ) (hr : 20 ≤ r) : w.data r = t.data r :=
    LocalDataFrame.keep pre (by
      simp only [LocalDataFrame.block, (scan_frame s).1, Bool.true_and, Bool.and_true]
      decide) hr
  have preIx (r : ℕ) (hr : 16 ≤ r) : w.index r = t.index r :=
    pre.index_frame (by
      simp only [Block.indexWritesBelow, (scan_frame s).2, Bool.true_and, Bool.and_true]
      decide) hr
  have old' := move_record (preData 24 (by decide)) (preIx 16 (by decide)) (preIx 24 (by decide)) oldTape
  have fw : Frame m w := frame_trans fv productKeep.frame
  have eql : w.data 23 = q := (fw.1 23 (.inl (by decide))).trans query
  have md' : Slot recorder.bracket w slot := by
    cases slot <;> simpa [Slot,recorder,V5ParametricBracketRAM.Layout.capture,
      V5ParametricBracketRAM.Layout.ordinal,fw.2 19 (.inl (by decide)),fw.2 23 (.inl (by decide))] using md
  have placed : V5StrictRecorder.Placement recorder := by
    constructor
    · decide
    · unfold V5ParametricBracketRAM.localIndex
      decide
  obtain ⟨recordedMem,kRec,chargeRec,tickRun,_,newHistory,tickFrame⟩ := V5StrictRecorder.tick_run recorder w slot
    (old++history s m q j) W placed products.safe_end md' old'
    ((preData 20 (by decide)).trans zero) ((fw.2 26 (.inr (by decide))).trans zeroI)
    (by
      intro k hk hpos hc
      change ratBits (w.data 23 / w.data 16) ≤ W
      have scoreEq : w.data 16 = totalScore s m j := hscore
      rw [eql,scoreEq]
      change 0 < w.data 16 at hpos
      exact width (by rwa [scoreEq] at hpos))
  have traceEq : V5StrictRecorder.historyStep recorder (old++history s m q j) w =
      old ++ history s m q (j+1) := by
    have scoreEq : w.data 16 = totalScore s m j := hscore
    unfold V5StrictRecorder.historyStep V5StrictRecorder.root history
    change (if 0 < w.data 16 then _ ++ [w.data 23 / w.data 16] else _) = _
    rw [eql,scoreEq,List.range_succ,List.filterMap_append]
    by_cases h : 0 < totalScore s m j <;> simp [h,List.append_assoc]
  have tickData (r : ℕ) (hr : r ≠ 24) : recordedMem.data r = w.data r := tickFrame.1 r hr
  have tickIndex (r : ℕ) (h16 : r ≠ 16) (h24 : r ≠ 24) : recordedMem.index r = w.index r :=
    tickFrame.2 r (not_or_intro h16 h24)
  have fromU (r : ℕ) (hr1 : ScanKeep r) (hr2 : r ≠ 16) (hr3 : r ≠ 24) : recordedMem.data r = u.data r :=
    (tickData r hr3).trans ((productKeep.1 r hr2).trans (scanKeep.1 r hr1))
  have hunit : recordedMem.data 18 = 1 := by
    rw [fromU 18 (by simp [ScanKeep]) (by decide) (by decide)]
    simpa [u,t₁,Memory.putData] using unit
  obtain ⟨y,upd,hi,fy,hunitY,hy⟩ := update_eval true tickRun.safe_end hunit
  have hb : ReadKey y 0 2 = best s true m (j+1) := by
    have k1 : ReadKey recordedMem 0 2 = best s true m j := by
      simpa [ReadKey, fromU 0 (by simp [ScanKeep]) (by decide) (by decide),
        fromU 2 (by simp [ScanKeep]) (by decide) (by decide),u,t₁,Memory.putData] using best_eq
    have k2 : ReadKey recordedMem 4 6 = key s m j := by
      simpa [ReadKey,fromU 4 (by simp [ScanKeep]) (by decide) (by decide),
        fromU 6 (by simp [ScanKeep]) (by decide) (by decide)] using hu
    rw [hy,k1,k2,tickData 16 (by decide),hscore]
    rfl
  let z₁ := y.putIndex 4 (y.index 4+s)
  let z := z₁.putIndex 6 (y.index 6+s)
  let next := z.putIndex 2 (z.index 2+1)
  have adv₁ := advance_eval y upd.safe 4 s
  have adv₂ := advance_eval z₁ adv₁.safe_end 6 s
  have adv : E P (.seq (advance 4 s) (advance 6 s)) y (s+s) z := by
    simpa [z,z₁,Memory.putIndex] using adv₁.seq adv₂
  obtain ⟨kAfter,afterBound,afterRun⟩ := upd.seq (exactStep adv)
  have go : E P (outer s) t (2+(kScan+(kProduct+(kRec+kAfter)))) z :=
    loads.seq (scans.seq (products.seq (tickRun.seq afterRun)))
  have hf : Frame m z := frame_trans fw (frame_trans (recorder_frame tickFrame)
    (frame_trans fy (frame_trans (frame_index (y.index 4+s) (by decide : 4 % 2 = 0 ∧ 4 < 26))
      (frame_index (y.index 6+s) (by decide : 6 % 2 = 0 ∧ 6 < 26)))))
  have idx (r : ℕ) (hp : ScanKeep r) (hn : r ≠ 16) (h24 : r ≠ 24) : y.index r = t.index r := by
    rw [hi,tickIndex r hn h24,productKeep.2 r hn,scanKeep.2 r hp]
    rfl
  have recData (r : ℕ) (hr : 20 ≤ r) : next.data r = recordedMem.data r := by
    change z.data r = recordedMem.data r
    exact LocalDataFrame.keep afterRun (by simp [update,lexBranch,copyKey,Block.straight,LocalDataFrame.block,
      LocalDataFrame.instr,advance_data]) hr
  have recIx (r : ℕ) (hr : 16 ≤ r) : next.index r = recordedMem.index r := by
    have same := afterRun.index_frame (R := 16) (by
      simp [update,lexBranch,copyKey,Block.straight,Block.indexWritesBelow,Instr.indexWritesBelow,
        advance_idx _ _ (by decide : 4 < 16),advance_idx _ _ (by decide : 6 < 16)]) hr
    exact (Memory.putIndex_ne _ (by omega : r ≠ 2) _).trans same
  refine ⟨z,_,by omega,go,⟨go.safe_end,frame_trans hf (frame_index _ (by decide)),
    ?_,?_,?_,hunitY.trans hunit,hb⟩, ?_, ?_⟩
  · simp [next,z,z₁,Memory.putIndex,idx 2 (by simp [ScanKeep]) (by decide) (by decide),hj']
  · simp only [next,z,z₁,Memory.putIndex,Function.update_of_ne (by decide : 4 ≠ 2),
      Function.update_of_ne (by decide : 4 ≠ 6),Function.update_self]
    rw [idx 4 (by simp [ScanKeep]) (by decide) (by decide),h₁,cell,cell,Nat.mul_succ,Nat.add_assoc]
  · simp only [next,z,z₁,Memory.putIndex,Function.update_of_ne (by decide : 6 ≠ 2),Function.update_self]
    rw [idx 6 (by simp [ScanKeep]) (by decide) (by decide),h₂,cell,cell,Nat.mul_succ,Nat.add_assoc]
  · rw [recData 20 (by decide),tickData 20 (by decide),preData 20 (by decide),zero]
  · rw [← traceEq]
    exact move_record (recData 24 (by decide)) (recIx 16 (by decide)) (recIx 24 (by decide)) newHistory

instance (s : ℕ) : (fragment s).FixedAccess := by
  unfold fragment block outer V5StrictRecorder.tick V5StrictRecorder.checkOrdinal V5StrictRecorder.storeRoot
  infer_instance

theorem run {s W : ℕ} {m : Mem} (q : ℚ) (slot : Option ℕ) (old : List ℚ)
    (layout : Layout s m) (safe : Safe (fun z => ratBits z ≤ W) s true m)
    (query : m.data 23 = q) (zero : m.data 20 = 0) (zeroI : m.index 26 = 0)
    (mode : Slot recorder.bracket m slot) (start : Recorded recorder slot old m)
    (width : ∀ i < m.index 50, 0 < totalScore s m i → ratBits (q / totalScore s m i) ≤ W) :
    ∃ t, (fragment s).Run (fun z => ratBits z ≤ W) m
      (cost s (m.index 50) (m.index 58) true+10*m.index 50) t ∧
      ReadKey t 0 2 = result s true m ∧ Frame m t ∧
      Recorded recorder slot (old ++ history s m q (m.index 50)) t := by
  let P := fun z : ℚ => ratBits z ≤ W
  let startMem := rowStart m
  have launch := row_start safe.input safe.one
  let Inv (j : ℕ) (t : Mem) : Prop :=
    OuterAt P s true m j t ∧ t.data 20 = 0 ∧ Recorded recorder slot (old++history s m q j) t
  have hi : Inv 0 (startMem.putIndex 2 0) := by
    refine ⟨⟨launch.safe_end,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · intro a ha
      simp [startMem,rowStart,Memory.putData,Memory.putIndex,kept_ne ha (by decide : 0%2=0 ∧ 0<26),
        kept_ne ha (by decide : 2%2=0 ∧ 2<26),kept_ne ha (by decide : 18%2=0 ∧ 18<26)]
    · intro a ha
      simp [startMem,rowStart,Memory.putData,Memory.putIndex,kept_ne ha (by decide : 2%2=0 ∧ 2<26),
        kept_ne ha (by decide : 4%2=0 ∧ 4<26),kept_ne ha (by decide : 6%2=0 ∧ 6<26)]
    · simp
    · simp [startMem,rowStart,cell]
    · simp [startMem,rowStart,cell]
    · simp [startMem,rowStart]
    · simp [startMem,rowStart,ReadKey,best]
    · simp [startMem,rowStart,zero]
    · have init := move_record (a := m) (b := startMem.putIndex 2 0)
        (by simp [startMem,rowStart]) (by simp [startMem,rowStart]) (by simp [startMem,rowStart]) start
      simpa [history] using init
  have hInv (j : ℕ) (t : Mem) (hr : Inv j t) :
      t.AllData P ∧ t.index 2 = j ∧ t.index 50 = m.index 50 :=
    ⟨hr.1.1, hr.1.2.2.1, hr.1.2.1.2 50 (Or.inr (by decide))⟩
  let B := 27+2*s+scanCost s (m.index 50)+productCost true (m.index 58)
  obtain ⟨v,k,hk,walk,inv⟩ := Block.Eval.forRange_invariant 2 50 (m.index 50) B Inv startMem
    launch.safe_end hi hInv (fun j hj t h =>
      outer_run layout safe query zeroI mode hj h.1 h.2.1 h.2.2 (width j hj))
  obtain ⟨hs,hf,_,_,_,_,hv⟩ := inv.1
  have lower : ReadKey v 52 54 = ReadKey m 52 54 := by
    simp [ReadKey,hf.1 52 (Or.inr (by decide)),hf.1 54 (Or.inr (by decide))]
  have upper : ReadKey v 56 58 = ReadKey m 56 58 := by
    simp [ReadKey,hf.1 56 (Or.inr (by decide)),hf.1 58 (Or.inr (by decide))]
  obtain ⟨t,⟨l,hl,clipRun⟩,endFrame,value⟩ := clip_eval hs (by rw [hv,upper]; exact best_le _ _ _ _)
  have resultEq : ReadKey t 0 2 = result s true m := by
    rw [value,hv,lower,upper,result]
  have tdata : t.data 24 = v.data 24 := LocalDataFrame.keep clipRun (by decide) (by decide : 3 ≤ 24)
  have ti₀ : t.index 16 = v.index 16 := clipRun.index_frame (R := 0) (by decide) (by decide)
  have ti₁ : t.index 24 = v.index 24 := clipRun.index_frame (R := 0) (by decide) (by decide)
  have bound : 5+(k+l) ≤ cost s (m.index 50) (m.index 58) true+10*m.index 50 := by
    unfold cost
    have h : B+3 = (20+2*s+scanCost s (m.index 50)+productCost true (m.index 58))+10 := by
      dsimp [B]; omega
    rw [h,Nat.mul_add] at hk
    omega
  exact ⟨t,(Callable.Fragment.Run.ofBlock (launch.seq (walk.seq clipRun))).mono bound,resultEq,
    frame_trans hf endFrame,move_record tdata ti₀ ti₁ inv.2.2⟩

end Trace

end EF1FPO.V5CutoffRAM
