import SantaClaus.Hardness.ListReader
import SantaClaus.Hardness.EqualityMachine

/-! Input sizes for the binary length budgets, including oversized Clique
parameters and lists containing signed numbers. The polynomial estimate
also applies before any grouping parameter has been selected. -/
noncomputable section
namespace SantaClaus.ListLengths
open ListRows EqualityMachine

def make (B : ℕ) (s : Source) (t H : ℕ) : ListPlan := ⟨B,s.k,s.V,t,H⟩

variable {n B t H : ℕ} {s : Source} {α : Type}

-- uses: EqualityMachine.pack_length
theorem fields (xs : List α) (e : α → Word) :
    (pack (xs.map e)).length = 2 * (xs.map fun x => (e x).length).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,pack_length,ih,List.map_cons,List.sum_cons,List.length_cons]
    omega

-- uses: fields
theorem fields_bound {xs : List α} {e : α → Word} (h : ∀ x ∈ xs, (e x).length ≤ n) :
    (pack (xs.map e)).length ≤ xs.length*(2*n+1) := by
  have hm : ∀ x ∈ xs.map (fun x => (e x).length), x ≤ n := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h _ ha
  have hs := List.sum_le_length_nsmul _ _ hm
  rw [List.length_map,smul_eq_mul] at hs
  rw [fields]
  linarith

-- uses: fields_bound ListRows.width_le
theorem table_bound {rs : List (List α)} {e : α → Word} (hn : 1 ≤ n) (hk : rs.length ≤ n)
    (hv : width rs ≤ n) (he : ∀ x ∈ rs.flatten, (e x).length ≤ n+1) :
    (ListReader.table e rs).length ≤ 11*n^3 := by
  have hr : ∀ r ∈ rs, (pack (r.map e)).length ≤ 5*n^2 := by
    intro r hr
    have hlen : r.length ≤ n := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      exact ((width_le rs n).mp hv).2 i
    have h := fields_bound (xs := r) (e := e) (n := n+1)
      (fun x hx => he _ (List.mem_flatten.mpr ⟨r,hr,hx⟩))
    exact (h.trans (Nat.mul_le_mul_right _ hlen)).trans (by nlinarith)
  apply (fields_bound hr).trans
  apply (Nat.mul_le_mul_right _ hk).trans
  have h₂ : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  exact (Nat.mul_le_mul_left n (show 2*(5*n^2)+1 ≤ 11*n^2 by omega)).trans_eq (by ring)

-- uses: ListRows.width_le
theorem positive (hk : 1 ≤ s.k) : 1 ≤ s.V := by
  cases s with
  | sat => exact le_rfl
  | clique => exact le_max_left _ _
  | xor rs u => exact ((width_le rs _).mp le_rfl).1
  | sum rs u => exact ((width_le rs _).mp le_rfl).1
  | subset => exact le_rfl
  | grid => exact Nat.mul_pos hk hk

-- uses: table_bound fields_bound EqualityMachine.matrix_length EqualityMachine.pack_length EqualityMachine.nat_length satBits_length
theorem polynomial (hn : 1 ≤ n) (hk : s.k ≤ n) (hv : s.V ≤ n)
    (hm : ∀ x ∈ s.magnitudes, x.size ≤ n) : s.bits.length ≤ 2048*n^3 := by
  have h₁ : n ≤ n^2 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 2 by decide)
  have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have he : (pack []).length = 0 := rfl
  have mat {k : ℕ} (e : Fin k → Fin k → Bool) (hv : k ≤ n) :
      (CliqueProgram.matrix e).length ≤ 3*n^2 := by
    rw [matrix_length]
    apply (Nat.mul_le_mul hv (show 2*k+1 ≤ 3*n by omega)).trans
    exact le_of_eq (by ring)
  have hnat (x : ℕ) : (natBits x).length = x.size := Nat.size_eq_bits_len _
  have hint (x : ℤ) : (Source.intWord x).length = x.natAbs.size + 1 := by
    rw [Source.intWord,List.length_cons,hnat]
  cases s with
  | sat q =>
    change satSize q ≤ n at hk
    have hs := (satBits_length q).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show satSize q + 1 ≤ 2*n by omega) 2))
    rw [show 128*(2*n)^2 = 512*n^2 by ring] at hs
    simp only [Source.bits,pack_length,he]
    have := nat_length 0
    omega
  | clique g =>
    have hV : g.V ≤ n := (le_max_right _ _).trans hv
    change g.k ≤ n at hk
    change (pack [natBits 1,pack [natBits g.V,natBits g.k,CliqueProgram.matrix g.edge]]).length ≤ _
    simp only [pack_length,he]
    have := mat g.edge hV
    have ht := nat_length 1
    have hG := nat_length g.V
    have hK := nat_length g.k
    omega
  | grid k e =>
    change k ≤ n at hk
    change k*k ≤ n at hv
    change (pack [natBits 5,natBits k,CliqueProgram.matrix e]).length ≤ _
    simp only [pack_length,he]
    have := mat e hv
    have ht := nat_length 5
    have hK := nat_length k
    omega
  | xor rs u =>
    change ∀ x ∈ u :: rs.flatten, x.size ≤ n at hm
    have hm' (x : ℕ) (hx : x ∈ rs.flatten) : (natBits x).length ≤ n+1 :=
      (hnat x).trans_le ((hm x (List.mem_cons_of_mem _ hx)).trans (Nat.le_succ _))
    have hs := table_bound (rs := rs) hn hk hv hm'
    change (pack [natBits 2,ListReader.table natBits rs,natBits u]).length ≤ _
    simp only [pack_length,he]
    have hu := (hnat u).trans_le (hm u (by simp))
    have ht := nat_length 2
    omega
  | sum rs u =>
    have hm' (x : ℤ) (hx : x ∈ u :: rs.flatten) : (Source.intWord x).length ≤ n+1 := by
      rw [hint]
      exact Nat.succ_le_succ (hm _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have hs := table_bound (rs := rs) (e := Source.intWord) hn hk hv
      (fun x hx => hm' x (List.mem_cons_of_mem _ hx))
    change (pack [natBits 3,ListReader.table Source.intWord rs,Source.intWord u]).length ≤ _
    simp only [pack_length,he]
    have hu := hm' u (by simp)
    have ht := nat_length 3
    omega
  | subset xs u =>
    have hm' (x : ℤ) (hx : x ∈ u :: xs) : (Source.intWord x).length ≤ n+1 := by
      rw [hint]
      exact Nat.succ_le_succ (hm _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    have hs : (pack (xs.map Source.intWord)).length ≤ 5*n^2 := by
      have hx := fields_bound (xs := xs) (e := Source.intWord) (n := n+1)
        (fun x hx => hm' x (List.mem_cons_of_mem _ hx))
      exact (hx.trans (Nat.mul_le_mul_right _ hk)).trans (by nlinarith)
    simp only [Source.bits,pack_length,he]
    have hu := hm' u (by simp)
    have ht := nat_length 4
    omega

-- uses: positive
theorem valid (ht : 1 ≤ t) (hk : t ≤ s.k) (htH : t ≤ H)
    (hb : (ListPlan.constant B : ℝ) * (s.x / t) ≤ H) : (make B s t H).Valid := by
  exact ⟨ht,hk,positive (ht.trans hk),htH,hb⟩

-- uses: polynomial ListPlan.Valid.padding ListPlan.Valid.cover ListPlan.Valid.magnitude_bound
theorem source (h : (make B s t H).Valid) (hb : s.bounded B) :
    s.bits.length ≤ 2048*(2^H)^6 := by
  let p := make B s t H
  have h₁ : 1 ≤ 2^H := Nat.one_le_pow _ _ (by decide)
  have h₂ : 2^H ≤ (2^H)^2 := by simpa using Nat.pow_le_pow_right h₁ (show 1 ≤ 2 by decide)
  have hk : s.k ≤ (2^H)^2 :=
    h.padding.2.2.2.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  have hv : s.V ≤ (2^H)^2 := h.padding.2.2.1.trans h₂
  have hm (x : ℕ) (hx : x ∈ s.magnitudes) : x.size ≤ (2^H)^2 := by
    have hlt := (h.magnitude_bound (hb _ hx)).trans h.cover.1
    rw [ListPlan.base, ← Nat.pow_mul] at hlt
    have hs := Nat.size_le.mpr hlt
    have hc : p.chunk ≤ H := (Nat.le_succ _).trans h.padding.2.1
    have ht : p.t ≤ H := h.time
    exact hs.trans ((Nat.mul_le_mul hc ht).trans ((pow_two H).symm.le.trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)))
  have he := polynomial (h₁.trans h₂) hk hv hm
  rwa [← pow_mul] at he

-- uses: source EqualityMachine.pack_length EqualityMachine.nat_length
theorem input (h : (make B s t H).Valid) (hb : s.bounded B) :
    (EqualityMachine.input s t H).length + 1 ≤ 2^(20*H) ∧
      (padded s t H).length + 1 ≤ 2^(20*H) := by
  have hs := source h hb
  have ht : t ≤ H := h.time
  have hp : 1 ≤ t := h.positive
  have hm := nat_length t
  have hn := nat_length H
  have hH := Nat.lt_two_pow_self (n := H)
  have h₆ : 2^H ≤ (2^H)^6 := by
    simpa using Nat.pow_le_pow_right (show 0 < 2^H by positivity) (show 1 ≤ 6 by decide)
  have h₂ : 16384*(2^H)^6 ≤ 2^(20*H) := by
    rw [← Nat.pow_mul,show 16384 = 2^14 by norm_num,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : (EqualityMachine.input s t H).length ≤ 4096*(2^H)^6 + 2*t + 2*H + 3 := by
    simp only [EqualityMachine.input,pack_length, show (pack []).length = 0 by rfl]
    omega
  have hpad : (padded s t H).length = 2*(EqualityMachine.input s t H).length + 1 + 2^H := by
    simp only [padded,frame,List.length_append,List.length_replicate,List.length_cons]
    omega
  omega

end SantaClaus.ListLengths
