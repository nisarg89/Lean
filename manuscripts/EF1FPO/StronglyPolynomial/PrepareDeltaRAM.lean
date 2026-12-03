import EF1FPO.StronglyPolynomial.ScalarEnvelope
import EF1FPO.StronglyPolynomial.EllipsoidRAM

/-! Native reciprocal perturbation arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open OAI.Optimization.LinearProgramming RAM RAM.Callable

namespace EF1FPO.V5PrepareDeltaRAM

abbrev Mem := Memory ℚ
abbrev Safe (W : ℕ) := V5ScalarEnvelope.Safe W
abbrev Result (W : ℕ) := Block.Eval (Safe W)

def V (raw : ℕ) : ℕ := max 1 raw
def d (e : ℕ) : ℕ := 2 ^ e
def termA (k e raw : ℕ) : ℕ := 8 * (k + 1) * V raw * d e
def termB (n e raw : ℕ) : ℕ := 8 * n * V raw ^ n * d e
def termC (n e : ℕ) : ℕ := 8 * n ^ 2 * d e ^ 2
def bound (n k e raw : ℕ) : ℕ := max (termA k e raw) (max (termB n e raw) (termC n e))

def Entry (s : Mem) (n m k e raw : ℕ) : Prop :=
  s.index 30 = n ∧ s.index 4 = m ∧ s.index 38 = k ∧ s.data 20 = (e : ℚ) ∧ s.data 24 = (raw : ℚ)

def DataScratch (i : ℕ) : Prop := i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = 12 ∨ i = 16

def Output (s t : Mem) (n k e raw : ℕ) : Prop :=
  t.data 4 = (d e : ℚ) ∧ t.data 8 = (V raw ^ n : ℕ) ∧ t.data 12 = (bound n k e raw : ℚ) ∧
    t.data 16 = 1 / ((bound n k e raw : ℚ) + 1) ∧
    (∀ i, ¬ DataScratch i → t.data i = s.data i) ∧
    ∀ i, i ≠ 39 → i ≠ 40 → t.index i = s.index i

def Room (W cap : ℕ) : Prop := ∀ x ≤ cap, RAM.ratBits (x : ℚ) ≤ W

def countBody : Block := .seq (.op (.add 2 2 0)) (.op (.incr 39 39))
def readCount : Block := .seq (Block.straight [.const 0 1, .const 2 0, .addrConst 39 0])
  (.loop (.scalarLT 2 20) countBody)

def accumValue (mul : Bool) (start base j : ℕ) : ℕ :=
  if mul then start * base ^ j else start + j * base

def accumOp (mul : Bool) (dst src : ℕ) : Instr :=
  if mul then .mul dst dst src else .add dst dst src

def accum (mul : Bool) (dst src limit start : ℕ) : Block :=
  .seq (.op (.const dst start)) (.forRange 40 limit (.op (accumOp mul dst src)))

def maxCopy (dst src : ℕ) : Block :=
  .branch (.scalarLT dst src) (.op (.copy dst src)) (Block.straight [.copy dst dst, .copy dst dst])

def product (dst : ℕ) (rs : List ℕ) : Block := Block.straight (rs.map (.mul dst dst))
def triple (dst : ℕ) : Block := Block.straight (List.replicate 3 (.add dst dst dst))
def term (dst src : ℕ) (rs : List ℕ) : Block :=
  .seq (.op (.copy dst src)) (.seq (product dst rs) (triple dst))

def finish : Block := Block.straight [.add 16 12 0, .div 16 0 16]

def block : Block := .seq readCount <| .seq (V5EllipsoidRAM.pow2 4 40 39) <|
  .seq (.op (.copy 2 0)) <| .seq (maxCopy 2 24) <| .seq (accum true 8 2 30 1) <|
  .seq (accum false 12 0 38 1) <| .seq (term 12 12 [2,4]) <|
  .seq (accum false 2 0 30 0) <| .seq (term 16 2 [8,4]) <| .seq (maxCopy 12 16) <|
  .seq (term 16 2 [2,4,4]) <| .seq (maxCopy 12 16) finish

def fragment : Fragment := .ofBlock block
def cost (n k e : ℕ) : ℕ := 8 * e + 8 * n + 4 * k + 47

structure Numeric (n k e raw : ℕ) : Prop where
  one : 1 ≤ bound n k e raw + 1
  entries : e ≤ bound n k e raw + 1
  powTwo : d e ≤ bound n k e raw + 1
  power : ∀ j ≤ n, V raw ^ j ≤ bound n k e raw + 1
  kept : k + 1 ≤ bound n k e raw + 1
  rows : n ≤ bound n k e raw + 1

open Block.Eval

private theorem overwrite (s : Mem) (a : ℕ) (x y : ℚ) :
    (s.putData a x).putData a y = s.putData a y := by
  cases s
  simp [Memory.putData, Function.update_idem]

private theorem put_self (s : Mem) (a : ℕ) : s.putData a (s.data a) = s := by
  cases s
  simp [Memory.putData, Function.update_eq_self]

theorem bound_parts {n k e raw : ℕ} (hn : 0 < n) : Numeric n k e raw := by
  have hv : 0 < V raw := lt_of_lt_of_le (by decide) (le_max_left _ _)
  have hd : 0 < d e := by unfold d; positivity
  have hA : (k+1) * V raw * d e ≤ bound n k e raw + 1 := by
    calc
      _ ≤ 8 * ((k+1) * V raw * d e) := Nat.le_mul_of_pos_left _ (by decide)
      _ = termA k e raw := by unfold termA; ring
      _ ≤ bound n k e raw := le_max_left _ _
      _ ≤ _ := Nat.le_succ _
  have hB : n * V raw ^ n * d e ≤ bound n k e raw + 1 := by
    calc
      _ ≤ 8 * (n * V raw ^ n * d e) := Nat.le_mul_of_pos_left _ (by decide)
      _ = termB n e raw := by unfold termB; ring
      _ ≤ bound n k e raw := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ _ := Nat.le_succ _
  have hd' := (Nat.le_mul_of_pos_left (d e) (Nat.mul_pos (Nat.succ_pos k) hv)).trans hA
  refine ⟨Nat.succ_pos _, Nat.lt_two_pow_self.le.trans hd', hd', ?_, ?_, ?_⟩
  · intro j hj
    exact (Nat.pow_le_pow_right hv hj).trans
      ((Nat.le_mul_of_pos_left _ hn).trans ((Nat.le_mul_of_pos_right _ hd).trans hB))
  · exact (Nat.le_mul_of_pos_right _ hv).trans ((Nat.le_mul_of_pos_right _ hd).trans hA)
  · exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hv)).trans ((Nat.le_mul_of_pos_right _ hd).trans hB)

theorem readCount_correct {W cap e : ℕ} (s : Mem) (hs : Safe W s)
    (room : Room W cap) (hcap : 1 ≤ cap) (he : e ≤ cap) (hE : s.data 20 = (e : ℚ)) :
    Result W readCount s (4 * e + 4) (((s.putData 0 1).putData 2 (e : ℚ)).putIndex 39 e) := by
  let a := s.putData 0 1
  let st (j : ℕ) := (a.putData 2 (j : ℚ)).putIndex 39 j
  have hOne : RAM.ratBits (1 : ℚ) ≤ W := room 1 hcap
  have hsA : Safe W a := hs.putData _ hOne
  have ht (j : ℕ) (hj : j ≤ e) : Safe W (st j) :=
    (hsA.putData 2 (room j (hj.trans he))).putIndex _ _
  have hz : Safe W (a.putData 2 0) := hsA.putData _ (room 0 (Nat.zero_le _))
  have setup : Result W (Block.straight [.const 0 1, .const 2 0, .addrConst 39 0]) s 3 (st 0) :=
    (op_const s 0 1 hs hsA).seq ((op_const a 2 0 hsA hz).seq
      ((op_addrConst (a.putData 2 0) 39 0 hz (ht 0 (Nat.zero_le _))).seq (.skip (ht 0 (Nat.zero_le _)))))
  have each (j : ℕ) (hj : j < e) : (.scalarLT 2 20 : Cond).test (st j) = true ∧
      Result W countBody (st j) 2 (st (j+1)) := by
    refine ⟨by simpa [st, a, Cond.test, hE] using hj, ?_⟩
    let z := ((a.putData 2 ((j+1 : ℕ) : ℚ)).putIndex 39 j)
    have hz' : Safe W z := (hsA.putData 2 (room (j+1) ((Nat.succ_le_of_lt hj).trans he))).putIndex _ _
    have heq : (st j).putData 2 ((st j).data 2 + (st j).data 0) = z := by
      simp [st, z, a, Memory.putData, Memory.putIndex, Function.update_idem]
    have hidx : z.putIndex 39 (z.index 39 + 1) = st (j+1) := by simp [st, z]
    have first : Result W (.op (.add 2 2 0)) (st j) 1 z := by
      rw [← heq]
      exact op_add _ _ _ _ (ht j hj.le) (heq.symm ▸ hz')
    have next : Result W (.op (.incr 39 39)) z 1 (st (j+1)) := by
      rw [← hidx]
      exact op_incr _ _ _ hz' (hidx.symm ▸ ht _ (Nat.succ_le_of_lt hj))
    exact first.seq next
  have stop : (.scalarLT 2 20 : Cond).test (st e) = false := by simp [st, a, Cond.test, hE]
  have loop := loop_fixed (safe := Safe W) st e 2 each stop (ht e le_rfl)
  have ec : 3 + e * (2 + 2) + 1 = 4 * e + 4 := by omega
  simpa only [readCount, Nat.add_assoc 3, ← ec] using setup.seq loop

theorem accum_correct {W cap dst src limit start base q : ℕ} (mul : Bool) (s : Mem)
    (hs : Safe W s) (room : Room W cap) (hd : dst ≠ src) (hl : limit ≠ 40)
    (hv : s.data src = (base : ℚ)) (hq : s.index limit = q)
    (small : ∀ j ≤ q, accumValue mul start base j ≤ cap) :
    Result W (accum mul dst src limit start) s (4 * q + 3)
      ((s.putData dst (accumValue mul start base q : ℚ)).putIndex 40 q) := by
  let v := accumValue mul start base
  let t (j : ℕ) := (s.putData dst (v j : ℚ)).putIndex 40 j
  have ht (j : ℕ) (hj : j ≤ q) : Safe W (t j) := (hs.putData _ (room _ (small j hj))).putIndex _ _
  have hzero : v 0 = start := by cases mul <;> simp [v, accumValue]
  have hs' : Safe W (s.putData dst (start : ℚ)) := hs.putData _ (room _ (hzero ▸ small 0 (Nat.zero_le _)))
  have each (j : ℕ) (hj : j < q) : (.addrLT 40 limit : Cond).test (t j) = true ∧
      Result W (.seq (.op (accumOp mul dst src)) (.op (.incr 40 40))) (t j) 2 (t (j+1)) := by
    refine ⟨by simpa [t, Cond.test, hl, hq] using hj, ?_⟩
    let u := (s.putData dst (v (j+1) : ℚ)).putIndex 40 j
    have hu : Safe W u := (hs.putData _ (room _ (small _ (Nat.succ_le_of_lt hj)))).putIndex _ _
    have idx : u.putIndex 40 (u.index 40+1) = t (j+1) := by simp [u, t]
    have second : Result W (.op (.incr 40 40)) u 1 (t (j+1)) := by
      rw [← idx]
      exact op_incr _ _ _ hu (idx.symm ▸ ht _ (Nat.succ_le_of_lt hj))
    have first : Result W (.op (accumOp mul dst src)) (t j) 1 u := by
      cases mul
      · have hval : (t j).data dst + (t j).data src = (v (j+1) : ℚ) := by
          simp [t, hd.symm, hv, v, accumValue, Nat.succ_mul]; ring
        have eu : (t j).putData dst ((t j).data dst + (t j).data src) = u := by
          rw [hval]
          simp [t, u, Memory.putData, Memory.putIndex, Function.update_idem]
        rw [accumOp, ← eu]
        exact op_add _ _ _ _ (ht _ hj.le) (eu.symm ▸ hu)
      · have hval : (t j).data dst * (t j).data src = (v (j+1) : ℚ) := by
          simp [t, hd.symm, hv, v, accumValue, pow_succ]; ring
        have eu : (t j).putData dst ((t j).data dst * (t j).data src) = u := by
          rw [hval]
          simp [t, u, Memory.putData, Memory.putIndex, Function.update_idem]
        rw [accumOp, ← eu]
        exact op_mul _ _ _ _ (ht _ hj.le) (eu.symm ▸ hu)
    exact first.seq second
  have stop : (.addrLT 40 limit : Cond).test (t q) = false := by simp [t, Cond.test, hl, hq]
  have loop := loop_fixed (safe := Safe W) t q 2 each stop (ht q le_rfl)
  have ec : 1 + (1 + (q * (2 + 2) + 1)) = 4 * q + 3 := by omega
  rw [← ec]
  unfold accum Block.forRange
  refine (op_const s dst (start : ℚ) hs hs').seq ((op_addrConst _ 40 0 hs' ?_).seq ?_)
  · simpa [t, hzero] using ht 0 (Nat.zero_le _)
  · simpa only [t, hzero] using loop

theorem maxCopy_correct {W dst src : ℕ} (s : Mem) (hs : Safe W s) :
    Result W (maxCopy dst src) s 3 (s.putData dst (max (s.data dst) (s.data src))) := by
  unfold maxCopy
  by_cases h : s.data dst < s.data src
  · rw [max_eq_right h.le]
    exact .branchTrue (by simp [Cond.test, h]) (op_copy _ _ _ hs (hs.putData _ (hs _)))
  · rw [max_eq_left (le_of_not_gt h), put_self]
    have hc : Result W (.op (.copy dst dst)) s 1 s := by
      simpa only [put_self] using op_copy s dst dst hs (hs.putData _ (hs dst))
    exact .branchFalse (by simp [Cond.test, h]) (hc.seq (hc.seq (.skip hs)))

theorem product_correct {W cap dst x : ℕ} (rs : List ℕ) (vals : ℕ → ℕ) (s : Mem)
    (hs : Safe W s) (room : Room W cap) (hx : s.data dst = (x : ℚ))
    (hf : ∀ i ∈ rs, i ≠ dst ∧ 0 < vals i ∧ s.data i = (vals i : ℚ))
    (small : x * (rs.map vals).prod ≤ cap) :
    Result W (product dst rs) s rs.length (s.putData dst (x * (rs.map vals).prod : ℕ)) := by
  induction rs generalizing s x with
  | nil =>
    simpa only [product, List.map_nil, List.prod_nil, Nat.mul_one, List.length_nil,
      Block.straight, ← hx, put_self] using (Block.Eval.skip hs)
  | cons i rs ih =>
    obtain ⟨hi, _, hval⟩ := hf i (by simp)
    let z := s.putData dst ((x * vals i : ℕ) : ℚ)
    have hp : 0 < (rs.map vals).prod := by
      apply List.prod_pos
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact (hf j (List.mem_cons_of_mem _ hj)).2.1
    have hsmall : x * vals i * (rs.map vals).prod ≤ cap := by simpa [Nat.mul_assoc] using small
    have hz : Safe W z := hs.putData _ (room _ ((Nat.le_mul_of_pos_right _ hp).trans hsmall))
    have run : Result W (.op (.mul dst dst i)) s 1 z := by
      have heq : s.putData dst (s.data dst * s.data i) = z := by simp only [z, hx, hval, Nat.cast_mul]
      rw [← heq]
      exact op_mul _ _ _ _ hs (heq.symm ▸ hz)
    have rest := ih z hz (by simp [z]) (fun j hj => by
      obtain ⟨hjd, hjp, hjv⟩ := hf j (List.mem_cons_of_mem _ hj)
      exact ⟨hjd, hjp, by simpa [z, hjd] using hjv⟩) hsmall
    simpa [product, Block.straight, z, overwrite, Nat.mul_assoc, Nat.add_comm] using run.seq rest

theorem term_correct {W cap dst src x : ℕ} (rs : List ℕ) (vals : ℕ → ℕ) (s : Mem)
    (hs : Safe W s) (room : Room W cap) (hx : s.data src = (x : ℚ))
    (hf : ∀ i ∈ rs, i ≠ dst ∧ 0 < vals i ∧ s.data i = (vals i : ℚ))
    (small : 8 * (x * (rs.map vals).prod) ≤ cap) :
    Result W (term dst src rs) s (rs.length + 4) (s.putData dst (8 * (x * (rs.map vals).prod) : ℕ)) := by
  let s₀ := s.putData dst (x : ℚ)
  let y := x * (rs.map vals).prod
  let u (b : ℕ) := s.putData dst ((b*y : ℕ) : ℚ)
  have hs₀ : Safe W s₀ := hs.putData _ (hx ▸ hs src)
  have init : Result W (.op (.copy dst src)) s 1 s₀ := by
    simpa only [s₀, hx] using op_copy s dst src hs (show Safe W (s.putData dst (s.data src)) by simpa only [hx] using hs₀)
  have hsY : y ≤ cap := by have h := small; change 8*y ≤ cap at h; omega
  have prod : Result W (product dst rs) s₀ rs.length (u 1) := by
    simpa [s₀, u, y, overwrite] using product_correct (dst := dst) (x := x) rs vals s₀ hs₀ room (by simp [s₀])
      (fun i hi => by
        obtain ⟨hn, hp, hv⟩ := hf i hi
        exact ⟨hn, hp, by simpa [s₀, hn] using hv⟩) hsY
  have hu {b : ℕ} (hb : b ≤ 8) : Safe W (u b) := hs.putData _ (room _ ((Nat.mul_le_mul_right y hb).trans small))
  have dbl (b : ℕ) (hb : 2*b ≤ 8) : Result W (.op (.add dst dst dst)) (u b) 1 (u (2*b)) := by
    have heq : (u b).putData dst ((u b).data dst + (u b).data dst) = u (2*b) := by
      simp [u, overwrite, Nat.cast_mul]; ring
    rw [← heq]
    exact op_add _ _ _ _ (hu (by omega)) (heq.symm ▸ hu hb)
  have htri : Result W (triple dst) (u 1) 3 (u 8) :=
    (dbl 1 (by decide)).seq ((dbl 2 (by decide)).seq ((dbl 4 (by decide)).seq (.skip (hu le_rfl))))
  have e : 1 + (rs.length + 3) = rs.length + 4 := by omega
  simpa only [term, e, u, y] using init.seq (prod.seq htri)
theorem block_correct {W H n m k e raw : ℕ} (s : Mem) (hs : Safe W s) (hn : 0 < n)
    (entry : Entry s n m k e raw) (hcap : bound n k e raw + 1 ≤ 2 ^ H) (hw : 3 + 2 * H ≤ W) :
    ∃ t, Result W block s (cost n k e) t ∧ Output s t n k e raw := by
  let cap := bound n k e raw + 1
  let dvd := d e
  let val := V raw
  let va := termA k e raw
  let vb := termB n e raw
  let vc := termC n e
  let bnd := bound n k e raw
  let delta : ℚ := 1 / ((bnd : ℚ) + 1)
  have bits (z : ℕ) (hz : z ≤ cap) : V5RamSize.Height H (z : ℚ) := by
    simp only [V5RamSize.Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨hz.trans hcap, Nat.one_le_pow _ _ (by decide)⟩
  have room : Room W cap := fun z hz => (bits z hz).ratBits.trans hw
  have hdelta : RAM.ratBits delta ≤ W := by
    have h := (bits cap le_rfl).inv.ratBits.trans hw
    simpa [delta, cap, bnd, Nat.cast_add, one_div] using h
  have hnum : Numeric n k e raw := bound_parts hn
  have hdp : 0 < dvd := by dsimp [dvd, d]; positivity
  have hvp : 0 < val := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hpvp : 0 < val ^ n := Nat.pow_pos hvp
  have ea : va ≤ cap := (le_max_left _ _ : va ≤ bnd).trans (Nat.le_succ _)
  have eb : vb ≤ cap := ((le_max_left _ _).trans (le_max_right _ _) : vb ≤ bnd).trans (Nat.le_succ _)
  have ec : vc ≤ cap := ((le_max_right _ _).trans (le_max_right _ _) : vc ≤ bnd).trans (Nat.le_succ _)
  obtain ⟨hnidx, _, hkidx, hE, hV⟩ := entry
  let a := ((s.putData 0 1).putData 2 (e : ℚ)).putIndex 39 e
  have r0 : Result W readCount s (4 * e + 4) a := readCount_correct s hs room hnum.one hnum.entries hE
  have hpow : e ≤ H := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hnum.powTwo.trans hcap)
  obtain ⟨u, r1, hD, ud, ui⟩ := V5EllipsoidRAM.pow2_correct 4 40 39 e W a
    r0.safe_end (by decide) (by simp [a]) (by omega)
  have hud (i : ℕ) (h0 : i ≠ 0) (h2 : i ≠ 2) (h4 : i ≠ 4) : u.data i = s.data i := by
    rw [ud i h4]
    simp [a, h0, h2]
  have hui (i : ℕ) (h39 : i ≠ 39) (h40 : i ≠ 40) : u.index i = s.index i := by
    rw [ui i h40]
    simp [a, h39]
  have u0 : u.data 0 = 1 := by rw [ud 0 (by decide)]; simp [a]
  have u4 : u.data 4 = (dvd : ℚ) := by simpa [dvd, d] using hD
  have u24 : u.data 24 = (raw : ℚ) := (hud _ (by decide) (by decide) (by decide)).trans hV
  have hu : Safe W u := r1.safe_end
  let s₂ := u.putData 2 1
  have r2 : Result W (.op (.copy 2 0)) u 1 s₂ := by
    simpa only [s₂, u0] using op_copy u 2 0 hu (hu.putData 2 (hu 0))
  let s₃ := s₂.putData 2 (val : ℚ)
  have r3 : Result W (maxCopy 2 24) s₂ 3 s₃ := by
    have hva : max (1 : ℚ) (raw : ℚ) = (val : ℚ) := by
      unfold val V
      push_cast
      rfl
    simpa [s₂, s₃, u24, hva] using maxCopy_correct (dst := 2) (src := 24) s₂ r2.safe_end
  let s₄ := (s₃.putData 8 (val ^ n : ℕ)).putIndex 40 n
  have r4 : Result W (accum true 8 2 30 1) s₃ (4*n+3) s₄ := by
    simpa [s₄, accumValue] using accum_correct (dst := 8) (src := 2) (limit := 30) (start := 1)
      (base := val) (q := n) true s₃ r3.safe_end room (by decide) (by decide) (by simp [s₃])
      (by simp [s₃, s₂, hui 30 (by decide) (by decide), hnidx])
      (fun j hj => by simpa [accumValue] using hnum.power j hj)
  let s₅ := (s₄.putData 12 (k+1 : ℕ)).putIndex 40 k
  have r5 : Result W (accum false 12 0 38 1) s₄ (4*k+3) s₅ := by
    have hv0 : s₄.data 0 = ((1 : ℕ) : ℚ) := by simp [s₄, s₃, s₂, u0]
    have hk' : s₄.index 38 = k := by simp [s₄, s₃, s₂, hui 38 (by decide) (by decide), hkidx]
    have hp (j : ℕ) (hj : j ≤ k) : accumValue false 1 1 j ≤ cap := by
      have hh := hnum.kept
      change k + 1 ≤ cap at hh
      simp [accumValue]; omega
    simpa [s₅, accumValue, Nat.add_comm] using accum_correct false s₄ r4.safe_end room
      (dst := 12) (src := 0) (limit := 38) (start := 1) (by decide) (by decide) hv0 hk' hp
  let s₆ := s₅.putData 12 (va : ℚ)
  have r6 : Result W (term 12 12 [2,4]) s₅ 6 s₆ := by
    let vals (j : ℕ) := if j = 2 then val else dvd
    have hf : ∀ i ∈ [2,4], i ≠ 12 ∧ 0 < vals i ∧ s₅.data i = (vals i : ℚ) := by
      intro i hi
      have hh : i = 2 ∨ i = 4 := by simpa using hi
      rcases hh with rfl | rfl
      · exact ⟨by decide, hvp, by simp [vals, s₅, s₄, s₃]⟩
      · exact ⟨by decide, hdp, by simp [vals, s₅, s₄, s₃, s₂, u4]⟩
    have hh : 8 * ((k+1) * (List.map vals [2,4]).prod) ≤ cap := by
      simpa [vals, va, termA, val, dvd, Nat.mul_assoc] using ea
    simpa [s₆, vals, va, termA, val, dvd, Nat.mul_assoc] using term_correct (dst := 12) (src := 12)
      (x := k+1) [2,4] vals s₅ r5.safe_end room (by simp [s₅]) hf hh
  let s₇ := (s₆.putData 2 (n : ℚ)).putIndex 40 n
  have r7 : Result W (accum false 2 0 30 0) s₆ (4*n+3) s₇ := by
    have hv0 : s₆.data 0 = ((1 : ℕ) : ℚ) := by simp [s₆, s₅, s₄, s₃, s₂, u0]
    have hn' : s₆.index 30 = n := by
      simp [s₆, s₅, s₄, s₃, s₂, hui 30 (by decide) (by decide), hnidx]
    simpa [s₇, accumValue] using accum_correct false s₆ r6.safe_end room
      (dst := 2) (src := 0) (limit := 30) (start := 0) (by decide) (by decide) hv0 hn'
      (fun j hj => by simpa [accumValue] using hj.trans hnum.rows)
  let s₈ := s₇.putData 16 (vb : ℚ)
  have r8 : Result W (term 16 2 [8,4]) s₇ 6 s₈ := by
    let vals (j : ℕ) := if j = 8 then val ^ n else dvd
    have hf : ∀ i ∈ [8,4], i ≠ 16 ∧ 0 < vals i ∧ s₇.data i = (vals i : ℚ) := by
      intro i hi
      have hh : i = 8 ∨ i = 4 := by simpa using hi
      rcases hh with rfl | rfl
      · exact ⟨by decide, hpvp, by simp [vals, s₇, s₆, s₅, s₄]⟩
      · exact ⟨by decide, hdp, by simp [vals, s₇, s₆, s₅, s₄, s₃, s₂, u4]⟩
    have hh : 8 * (n * (List.map vals [8,4]).prod) ≤ cap := by
      simpa [vals, vb, termB, val, dvd, Nat.mul_assoc] using eb
    simpa [s₈, vals, vb, termB, val, dvd, Nat.mul_assoc] using term_correct (dst := 16) (src := 2)
      (x := n) [8,4] vals s₇ r7.safe_end room (by simp [s₇]) hf hh
  let s₉ := s₈.putData 12 (max va vb : ℕ)
  have r9 : Result W (maxCopy 12 16) s₈ 3 s₉ := by
    have h₁ : s₈.data 12 = (va : ℚ) := by simp [s₈, s₇, s₆]
    have h₂ : s₈.data 16 = (vb : ℚ) := by simp [s₈]
    simpa [s₉, h₁, h₂, Nat.cast_max] using maxCopy_correct (dst := 12) (src := 16) s₈ r8.safe_end
  let s₁₀ := s₉.putData 16 (vc : ℚ)
  have r10 : Result W (term 16 2 [2,4,4]) s₉ 7 s₁₀ := by
    let vals (j : ℕ) := if j = 2 then n else dvd
    have hf : ∀ i ∈ [2,4,4], i ≠ 16 ∧ 0 < vals i ∧ s₉.data i = (vals i : ℚ) := by
      intro i hi
      have hh : i = 2 ∨ i = 4 := by simpa using hi
      rcases hh with rfl | rfl
      · exact ⟨by decide, hn, by simp [vals, s₉, s₈, s₇]⟩
      · exact ⟨by decide, hdp, by simp [vals, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, u4]⟩
    have hh : 8 * (n * (List.map vals [2,4,4]).prod) ≤ cap := by
      simpa [vals, vc, termC, dvd, pow_two, Nat.mul_assoc] using ec
    simpa [s₁₀, vals, vc, termC, dvd, pow_two, Nat.mul_assoc] using term_correct (dst := 16) (src := 2)
      (x := n) [2,4,4] vals s₉ r9.safe_end room (by simp [s₉, s₈, s₇]) hf hh
  let s₁₁ := s₁₀.putData 12 (bnd : ℚ)
  have r11 : Result W (maxCopy 12 16) s₁₀ 3 s₁₁ := by
    have h₁ : s₁₀.data 12 = ((max va vb : ℕ) : ℚ) := by simp [s₁₀, s₉]
    have h₂ : s₁₀.data 16 = (vc : ℚ) := by simp [s₁₀]
    simpa [s₁₁, h₁, h₂, bnd, bound, va, vb, vc, Nat.cast_max, max_assoc] using
      maxCopy_correct (dst := 12) (src := 16) s₁₀ r10.safe_end
  let s₁₂ := s₁₁.putData 16 (cap : ℚ)
  let t := s₁₁.putData 16 delta
  have h₁₂ : Safe W s₁₂ := r11.safe_end.putData _ (room _ le_rfl)
  have ht : Safe W t := r11.safe_end.putData _ hdelta
  have h₀ : s₁₁.data 0 = 1 := by simp [s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, u0]
  have readd : Result W (.op (.add 16 12 0)) s₁₁ 1 s₁₂ := by
    have heq : s₁₁.putData 16 (s₁₁.data 12 + s₁₁.data 0) = s₁₂ := by
      rw [h₀, show s₁₁.data 12 = (bnd : ℚ) by simp [s₁₁]]
      simp only [s₁₂, cap, bnd, Nat.cast_add, Nat.cast_one]
    rw [← heq]
    exact op_add _ _ _ _ r11.safe_end (heq.symm ▸ h₁₂)
  have rediv : Result W (.op (.div 16 0 16)) s₁₂ 1 t := by
    have hcapPos : 0 < (cap : ℚ) := by exact_mod_cast (show 0 < cap from Nat.succ_pos _)
    have hd₁ : s₁₂.data 16 = (cap : ℚ) := by simp [s₁₂]
    have hne : s₁₂.data 16 ≠ 0 := by rw [hd₁]; exact hcapPos.ne'
    have heq : s₁₂.putData 16 (s₁₂.data 0 / s₁₂.data 16) = t := by
      have hz : s₁₂.data 0 = 1 :=
        (Memory.putData_ne s₁₁ (by decide : 0 ≠ 16) (cap : ℚ)).trans h₀
      rw [hz, hd₁]
      simp only [s₁₂, t, overwrite, delta, cap, bnd, Nat.cast_add, Nat.cast_one]
    rw [← heq]
    exact op_div _ _ _ _ hne h₁₂ (heq.symm ▸ ht)
  have r12 : Result W finish s₁₁ 2 t := readd.seq (rediv.seq (.skip ht))
  have all := r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq
    (r7.seq (r8.seq (r9.seq (r10.seq (r11.seq r12)))))))))))
  refine ⟨t, ?_, ?_⟩
  · unfold block cost
    convert all using 1 <;> omega
  · refine ⟨?_, ?_, ?_, by simp [t, delta, bnd], ?_, ?_⟩
    · simp [t, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, u4, dvd]
    · simp [t, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, val]
    · simp [t, s₁₁, bnd]
    · intro i hi
      have h0 : i ≠ 0 := fun h => hi (.inl h)
      have h2 : i ≠ 2 := fun h => hi (.inr (.inl h))
      have h4 : i ≠ 4 := fun h => hi (.inr (.inr (.inl h)))
      have h8 : i ≠ 8 := fun h => hi (.inr (.inr (.inr (.inl h))))
      have h12 : i ≠ 12 := fun h => hi (.inr (.inr (.inr (.inr (.inl h)))))
      have h16 : i ≠ 16 := fun h => hi (.inr (.inr (.inr (.inr (.inr h)))))
      simpa [t, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, h0, h2, h4, h8, h12, h16]
        using hud i h0 h2 h4
    · intro i h39 h40
      simpa [t, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, h40] using hui i h39 h40

theorem fixedAccess : Fragment.FixedAccess fragment := by
  unfold fragment
  infer_instance

theorem cost_bound {n m k e : ℕ} (hk : k ≤ m) (he : e ≤ n * m) :
    cost n k e ≤ RAM.polyBound 60 2 (n + m) := by
  have hnm : n*m ≤ (n+m)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul (show n ≤ n+m by omega) (show m ≤ n+m by omega)
  have hGrow : (n+m+1)^2 = (n+m)^2 + 2*(n+m) + 1 := by ring
  unfold cost RAM.polyBound
  rw [hGrow]
  omega

theorem trace_correct {W H n m k e raw : ℕ} (s : Mem) (hs : Safe W s) (hn : 0 < n)
    (entry : Entry s n m k e raw) (hcap : bound n k e raw + 1 ≤ 2 ^ H) (hw : 3 + 2 * H ≤ W) :
    ∃ (t : Mem) (tr : Fin (cost n k e + 1) → RAM.State ℚ),
      RAM.Trace (fragment.emit 0) (s.atPC 0) (cost n k e) tr ∧
      tr (Fin.last (cost n k e)) = t.atPC (0 + fragment.size) ∧
      (∀ i, RAM.scalarBound W (tr i)) ∧ Output s t n k e raw := by
  obtain ⟨t, hr, hout⟩ := block_correct s hs hn entry hcap hw
  have hrun : Execution (fragment.emit 0) (RAM.scalarBound W) (s.atPC 0) (cost n k e)
      (t.atPC (0 + fragment.size)) := hr.compile_correct (CodeAt.whole _)
  obtain ⟨tr, ht, hend, safe⟩ := hrun.to_trace
  exact ⟨t, tr, ht, hend, safe, hout⟩

theorem run_prepared {n m W raw : ℕ} {hn : 0 < n} {a b : V5Preparation.Table n m}
    (P : EF1FPO.Preparation (V5Preparation.integral hn a b) true) (hP : P.IsPreparation)
    (s : Mem) (hs : Safe W s) (hw : V5ScalarEnvelope.width V5ScalarEnvelope.Q a b ≤ W)
    (entry : Entry s n m P.keptCount P.positiveEntries.card raw) (hmax : V raw = P.maxValue) :
    ∃ t, fragment.Run (fun q => RAM.ratBits q ≤ W) s (RAM.polyBound 60 2 (n + m)) t ∧
      Output s t n P.keptCount P.positiveEntries.card raw ∧
      t.data 12 = (P.perturbationBound : ℚ) ∧ t.data 16 = P.perturbation := by
  let L := V5ScalarEnvelope.inputBits a b
  let H := V5Preparation.deltaBits n m L
  have ⟨ha, hb⟩ := V5ScalarEnvelope.input_components a b
  have heq : bound n P.keptCount P.positiveEntries.card raw = P.perturbationBound := by
    simp [bound, termA, termB, termC, d, hmax, EF1FPO.Preparation.perturbationBound]
  have hcap : bound n P.keptCount P.positiveEntries.card raw + 1 ≤ 2 ^ H := by
    rw [heq]
    exact V5Preparation.delta_height P hP L ha hb
  have hH : H ≤ V5Preparation.preparedBits n m L := by
    unfold H V5Preparation.preparedBits
    omega
  have hh : H ≤ 16 * (V5ScalarEnvelope.inputSize a b)^3 :=
    hH.trans (V5ScalarEnvelope.prepared_height P hP).2.1
  have hw' : 3+2*H ≤ W := (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) 3).trans
    ((V5ScalarEnvelope.scalar_domination a b).2.2.2.1.trans hw)
  obtain ⟨t, hr, ht⟩ := block_correct s hs hn entry hcap hw'
  have run : fragment.Run (fun q => RAM.ratBits q ≤ W) s (cost n P.keptCount P.positiveEntries.card) t :=
    Fragment.Run.ofBlock hr
  refine ⟨t, run.mono (cost_bound (V5Preparation.keptCount_le P hP) (V5Preparation.positiveEntries_le P hP)),
    ht, ?_, ?_⟩
  · simpa only [heq] using ht.2.2.1
  · rw [P.perturbation_reciprocal]
    simpa only [heq] using ht.2.2.2.1

end EF1FPO.V5PrepareDeltaRAM
