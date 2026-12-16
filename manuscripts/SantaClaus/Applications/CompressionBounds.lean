import SantaClaus.Applications.CompressionInteger
import SantaClaus.Applications.CompressionXor

/-! The same query budget works before and after every bisection. -/
noncomputable section
namespace SantaClaus.Compression
open PrimeCompression

variable {k q m j : ℕ}

def Padded (k q a : ℕ) (s : Source) : Prop :=
  s.lists ∧ s.k = k ∧ s.V = 2^q ∧ s.a = a ∧ s.bounded 14

-- uses:
theorem pad_width {V : ℕ} (h : 1 ≤ V) :
    2^(V.size+1) ≤ 4*V ∧ ((V.size : ℝ)+2) ≤ 3*lg (2*V) := by
  have hs : 0 < V.size := Nat.size_pos.mpr h
  have hp : 2^V.size ≤ 2*V := by
    calc
      _ = 2*2^(V.size-1) := by rw [← pow_succ',Nat.sub_add_cancel hs]
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.lt_size.mp (by omega))
  have hl : (V.size:ℝ) ≤ lg (2*V) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast hp
  have ha : (1:ℝ) ≤ V.size := by exact_mod_cast hs
  rw [pow_succ]
  exact ⟨by omega,by linarith⟩

-- uses: ListRows.width_le
theorem row_width {α : Type} (f : ℕ → Bits q → α) (hk : 1 ≤ k) :
    ListRows.width (rows k q f) = 2^q := by
  have hl (i : Fin (rows k q f).length) :
      ((rows k q f).get i).length = 2^q := by
    unfold rows at *
    rw [List.get_ofFn,List.length_ofFn]
  apply Nat.le_antisymm
  · exact (ListRows.width_le _ _).mpr ⟨Nat.one_le_two_pow,fun i => (hl i).le⟩
  · let i : Fin (rows k q f).length := ⟨0,by simp [rows]; omega⟩
    exact (hl i).symm.le.trans (((ListRows.width_le _ _).mp le_rfl).2 i)

-- uses:
theorem query_x {s : Source} (hk : s.k = k) (hV : s.V = 2^q) :
    s.x = ↑(k*(q+1)) := by
  rw [Source.x,hk,hV,Nat.cast_pow,Nat.cast_ofNat,← pow_succ']
  change (k:ℝ) * Real.logb 2 ((2:ℝ)^(q+1)) = _
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

-- uses: lift_size row_width query_x
theorem int_padded (v : ListCells.Values) (u : ℤ) (w : Word)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hm : 1 ≤ m) (hM : m ≤ 2^seedBits (k*q)) (hj : j ≤ k) :
    Padded k q 6 (intQuery k q v u w m j) := by
  let f := fun i (z : Bits q) => v i (column (fixBit w i z)) % m
  have hr : (intQuery k q v u w m j).k = k := List.length_ofFn
  have hc : (intQuery k q v u w m j).V = 2^q := row_width f hk
  refine ⟨trivial,hr,hc,rfl,?_⟩
  intro z hz
  rw [query_x hr hc]
  suffices h : z.size ≤ 6*(k*q)+8 by
    have : z.size ≤ 14*(k*(q+1)) := by rw [Nat.mul_succ]; omega
    exact_mod_cast this
  change z ∈ ((lift u m j) :: (rows k q f).flatten).map Int.natAbs at hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  rcases List.mem_cons.mp hx with rfl|h
  · exact lift_size hm hM hj (Nat.le_mul_of_pos_right k hq) _
  obtain ⟨r,hrr,hx⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrr
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
  have bound := lift_size hm hM (Nat.zero_le k) (Nat.le_mul_of_pos_right k hq)
    (v i.val (column (fixBit w i.val (Enumeration.decode (Equiv.refl (Fin q)) a.val))))
  simpa only [lift,Nat.cast_zero,zero_mul,add_zero] using bound

-- uses: shrink_lt row_width query_x
theorem xor_padded {d : ℕ} (v : Naturals) (u : ℕ) (w : Word)
    (r : LinearCompression.Seed d (k*q+4)) (hk : 1 ≤ k) :
    Padded k q 4 (xorQuery k q v u w r) := by
  let f := fun i (z : Bits q) => shrink r (v i (column (fixBit w i z)))
  have hr : (xorQuery k q v u w r).k = k := List.length_ofFn
  have hc : (xorQuery k q v u w r).V = 2^q := row_width f hk
  refine ⟨trivial,hr,hc,rfl,?_⟩
  intro z hz
  rw [query_x hr hc]
  suffices h : z < 2^(k*q+4) by
    have h' := Nat.size_le.mpr h
    have : z.size ≤ 14*(k*(q+1)) := by rw [Nat.mul_succ]; omega
    exact_mod_cast this
  change z ∈ shrink r u :: (rows k q f).flatten at hz
  rcases List.mem_cons.mp hz with rfl|h
  · exact shrink_lt _ _
  obtain ⟨a,ha,hz⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact shrink_lt r _

end SantaClaus.Compression

