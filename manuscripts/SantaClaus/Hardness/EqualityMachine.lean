import SantaClaus.Hardness.SATProgram
import SantaClaus.Hardness.CliqueProgram
import Algorithms.SC.Padding

/-! A uniform machine for the three varieties of grouped equality constraints.
It first reads the binary budget, appends exactly 2^H bits and runs the finite list compiler. -/
noncomputable section
namespace SantaClaus.EqualityMachine
open Complexity

def input (s : Source) (t H : ℕ) := pack [s.bits, natBits t, natBits H]
def padded (s : Source) (t H : ℕ) := frame (input s t H) ++ List.replicate (2^H) true

def applySource (s : Word) (t H y : ℕ) :=
  let tag := (fieldAt s 0).length
  let b := fieldAt s 1
  if tag = 0 then SATProgram.output b t H y
  else if tag = 1 then CliqueProgram.output false (cappedNat (fieldAt b 1) y)
      (cappedNat (fieldAt b 0) y) (fieldAt b 2) t H y
  else let k := cappedNat b y
       CliqueProgram.output true k (k*k) (fieldAt s 2) t H y

def program (w : Word) :=
  let z := frameBody w
  let y := (w.length+1)^2
  applySource (fieldAt z 0) (cappedNat (fieldAt z 1) y) (cappedNat (fieldAt z 2) y) y

def Admissible (s : Source) : Prop :=
  (∃ q, s = .sat q) ∨ (∃ g : CliqueInput, s = .clique g ∧ g.k ≤ g.V) ∨
    ∃ k e, s = .grid k e

def Correct (s : Source) (t H : ℕ) (w : Word) : Prop :=
  (w = [] ∧ ¬s.yes) ∨ ∃ x : GapSource, w = gapBits x ∧ GapValid x ∧
    x.H = H ∧ x.d = 3 ∧ x.K ≤ t ^ (if s.a = 3 then 1 else 2 : ℕ) ∧ (gapYes x ↔ s.yes)

variable {t H y V : ℕ}

-- uses: SATProgram.output_fp CliqueProgram.output_fp fieldAt_fp cappedNat_fp frameBody_fp
theorem program_fp : program ∈ FP := by
  have l := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  have y := l.mul l
  have s := fieldAt_fp frameBody_fp (UnaryFn.const 0)
  have t := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 1)) y
  have H := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 2)) y
  have tag := UnaryFn.length (fieldAt_fp s (UnaryFn.const 0))
  have b := fieldAt_fp s (UnaryFn.const 1)
  have k := cappedNat_fp b y
  have sat := SATProgram.output_fp b t H y
  have clique := CliqueProgram.output_fp false
    (cappedNat_fp (fieldAt_fp b (UnaryFn.const 1)) y)
    (cappedNat_fp (fieldAt_fp b (UnaryFn.const 0)) y) (fieldAt_fp b (UnaryFn.const 2)) t H y
  have grid := CliqueProgram.output_fp true k (k.mul k) (fieldAt_fp s (UnaryFn.const 2)) t H y
  unfold program
  simp only [pow_two]
  exact (FPPred.eq tag (UnaryFn.const 0)).ite_mem_FP sat
    ((FPPred.eq tag (UnaryFn.const 1)).ite_mem_FP clique grid)

-- uses: frame_split fieldAt_pack cappedNat_bits
theorem program_input (s : Source) (ht : t ≤ H) :
    program (padded s t H) = applySource s.bits t H (((padded s t H).length+1)^2) ∧
    (2^H)^2 ≤ ((padded s t H).length+1)^2 := by
  have h : 2^H ≤ (padded s t H).length + 1 := by
    simp only [padded,List.length_append,List.length_replicate]
    omega
  have hp := Nat.pow_le_pow_left h 2
  have hH := (Nat.lt_two_pow_self (n := H)).le.trans
    ((Nat.pow_le_pow_right (by positivity : 0 < 2^H) (show 1 ≤ 2 by decide)).trans'
      (le_of_eq (pow_one _).symm))
  refine ⟨?_,hp⟩
  have hf : frameBody (padded s t H) = input s t H := (frame_split _ _).1
  rw [program,hf]
  unfold input
  rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp),fieldAt_pack _ 2 (by simp)]
  simp only [List.getElem_cons_zero,List.getElem_cons_succ,cappedNat_bits (hH.trans hp),
    cappedNat_bits (ht.trans (hH.trans hp))]

-- uses:
theorem sat_cap (q : SATInput) (ht : 1 ≤ t) (htH : t ≤ H)
    (hb : 24 * ((Source.sat q).x / t) ≤ H) :
    24*satSize q ≤ H*t ∧ satSize q ≤ (2^H)^2 := by
  have h₂ : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [Source.x,Source.k,Source.V,Nat.cast_one,mul_one,h₂] at hb
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0 : ℝ) < t)] at hb
  have h : 24*satSize q ≤ H*t := by exact_mod_cast hb
  have h' : satSize q ≤ H*t := by omega
  have hH := Nat.lt_two_pow_self (n := H)
  rw [pow_two]
  exact ⟨h,h'.trans (Nat.mul_le_mul hH.le (htH.trans hH.le))⟩

-- uses: vertexLabels_budget
theorem graph_cap {k : ℕ} (ht : 1 ≤ t) (hk : t ≤ k) (hv : 1 ≤ V)
    (hb : 24 * ((k : ℝ) * lg (2 * V) / t) ≤ H) :
    8 * ((k : ℝ) * lg (2 * V) / t) ≤ H ∧ V ≤ 2^H := by
  have hb' : 8 * ((k : ℝ) * lg (2 * V) / t) ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have h := vertexLabels_budget ht hv hb'
  have hs : V.size ≤ H := by
    apply Nat.le_of_mul_le_mul_right (c := t) _ ht
    calc
      _ ≤ V.size * k := Nat.mul_le_mul_left _ hk
      _ ≤ 8*k*V.size := by rw [mul_comm V.size, mul_assoc]; omega
      _ ≤ _ := h
  exact ⟨hb',(Nat.size_le.mp hs).le⟩

-- uses: fieldAt_pack SATProgram.output_spec sat_cap
theorem sat_correct (q : SATInput) (ht : 1 ≤ t) (hk : t ≤ satSize q) (htH : t ≤ H)
    (hb : 24 * ((Source.sat q).x / t) ≤ H) (hy : (2^H)^2 ≤ y) :
    Correct (.sat q) t H (applySource (Source.sat q).bits t H y) := by
  obtain ⟨hc,hn⟩ := sat_cap q ht htH hb
  have hpow : 2^H ≤ y := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by positivity : 0 < 2^H) (show 1 ≤ 2 by decide)).trans hy
  have ha : applySource (Source.sat q).bits t H y = SATProgram.output (satBits q) t H y := by
    rw [Source.bits]
    simp only [applySource]
    rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp)]
    simp only [List.getElem_cons_zero,
      List.getElem_cons_succ]
    rfl
  rw [ha]
  rcases SATProgram.output_spec q ht hk hc hpow (hn.trans hy) with h | ⟨x,hx,hv,hh,hd,he,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨x,hx,hv,hh,hd,by simpa [Source.a] using he.le,hs⟩

-- uses: fieldAt_pack cappedNat_bits CliqueProgram.ordinary_spec graph_cap
theorem clique_correct (g : CliqueInput) (ht : 1 ≤ t) (hk : t ≤ g.k) (hV : g.k ≤ g.V)
    (htH : t ≤ H) (hb : 24 * ((Source.clique g).x / t) ≤ H) (hy : (2^H)^2 ≤ y) :
    Correct (.clique g) t H (applySource (Source.clique g).bits t H y) := by
  have hv := (ht.trans hk).trans hV
  have hb' : 24 * ((g.k : ℝ) * lg (2*g.V) / t) ≤ H := by
    simpa only [Source.x,Source.k,Source.V,max_eq_right hv] using hb
  obtain ⟨h,hc⟩ := graph_cap ht hk hv hb'
  have hpow : 2^H ≤ y := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by positivity : 0 < 2^H) (show 1 ≤ 2 by decide)).trans hy
  have h' : 8 * ((Source.clique g).x / t) ≤ H := by
    simpa only [Source.x,Source.k,Source.V,max_eq_right hv] using h
  have ha : applySource (Source.clique g).bits t H y =
      CliqueProgram.output false g.k g.V (CliqueProgram.matrix g.edge) t H y := by
    have hl : (natBits 1).length = 1 := rfl
    rw [Source.bits]
    simp only [applySource]
    rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp)]
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,hl,one_ne_zero,↓reduceIte,cliqueBits]
    rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp),fieldAt_pack _ 2 (by simp)]
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,cappedNat_bits (hc.trans hpow),
      cappedNat_bits (hV.trans (hc.trans hpow))]
    rfl
  rw [ha]
  exact CliqueProgram.ordinary_spec g ht hk hV (ht.trans htH) h' hpow

-- uses: fieldAt_pack cappedNat_bits CliqueProgram.grid_spec graph_cap
theorem grid_correct {k : ℕ} (e : Fin (k*k) → Fin (k*k) → Bool)
    (ht : 1 ≤ t) (hk : t ≤ k) (htH : t ≤ H)
    (hb : 24 * ((Source.grid k e).x / t) ≤ H) (hy : (2^H)^2 ≤ y) :
    Correct (.grid k e) t H (applySource (Source.grid k e).bits t H y) := by
  have hv : 1 ≤ k*k := Nat.mul_pos (ht.trans hk) (ht.trans hk)
  obtain ⟨h,hc⟩ := graph_cap ht hk hv (H := H) hb
  have hpow : 2^H ≤ y := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by positivity : 0 < 2^H) (show 1 ≤ 2 by decide)).trans hy
  have hl := (Nat.le_mul_of_pos_right k (ht.trans hk)).trans (hc.trans hpow)
  have ha : applySource (Source.grid k e).bits t H y =
      CliqueProgram.output true k (k*k) (CliqueProgram.matrix e) t H y := by
    have htag : (natBits 5).length = 3 := rfl
    rw [Source.bits]
    simp only [applySource]
    rw [fieldAt_pack _ 0 (by simp),fieldAt_pack _ 1 (by simp),fieldAt_pack _ 2 (by simp)]
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,htag,cappedNat_bits hl]
    rfl
  rw [ha]
  exact CliqueProgram.grid_spec e ht hk (ht.trans htH) h hpow

-- uses:
theorem matrix_length (e : Fin V → Fin V → Bool) :
    (CliqueProgram.matrix e).length = V*(2*V+1) := by
  unfold CliqueProgram.matrix tab pack
  simp only [List.length_flatMap,List.map_ofFn,Function.comp_def,frame,List.length_append,
    List.length_replicate,List.length_cons,List.length_ofFn,List.ofFn_const,List.sum_replicate,
    smul_eq_mul]
  ring

-- uses:
theorem pack_length (x : Word) (xs : List Word) :
    (pack (x :: xs)).length = 2*x.length + 1 + (pack xs).length := by
  simp [pack,frame]
  omega

-- uses:
theorem nat_length (n : ℕ) : (natBits n).length ≤ n := by
  rw [natBits,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

-- uses: matrix_length pack_length nat_length satBits_length sat_cap graph_cap
theorem source_length {s : Source} (hs : Admissible s) (ht : 1 ≤ t) (hk : t ≤ s.k)
    (htH : t ≤ H) (hb : 24 * (s.x / t) ≤ H) :
    s.bits.length ≤ 2048*(2^H)^4 := by
  have h1 : 1 ≤ 2^H := Nat.one_le_pow _ _ (by decide)
  have h2 : 2^H ≤ (2^H)^2 := by
    simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 2 by decide)
  have h4 : (2^H)^2 ≤ (2^H)^4 := Nat.pow_le_pow_right h1 (by decide)
  have mat {n : ℕ} (e : Fin n → Fin n → Bool) (hn : n ≤ 2^H) :
      (CliqueProgram.matrix e).length ≤ 3*(2^H)^2 := by
    rw [matrix_length]
    apply (Nat.mul_le_mul hn (by omega : 2*n + 1 ≤ 3*2^H)).trans
    exact le_of_eq (by ring)
  have he : (pack []).length = 0 := rfl
  rcases hs with ⟨q,rfl⟩ | ⟨g,rfl,hv⟩ | ⟨k,e,rfl⟩
  · obtain ⟨_,hc⟩ := sat_cap q ht htH hb
    have hq := (satBits_length q).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show satSize q + 1 ≤ 2*(2^H)^2 by omega) 2))
    rw [show (2*(2^H)^2)^2 = 4*(2^H)^4 by ring] at hq
    rw [Source.bits,pack_length,pack_length,he]
    have := nat_length 0
    omega
  · change t ≤ g.k at hk
    have hp := (ht.trans hk).trans hv
    have hb' : 24 * ((g.k : ℝ) * lg (2*g.V) / t) ≤ H := by
      simpa only [Source.x, Source.k, Source.V,max_eq_right hp] using hb
    have hc := (graph_cap ht hk hp hb').2
    change (pack [natBits 1,pack [natBits g.V,natBits g.k,CliqueProgram.matrix g.edge]]).length ≤ _
    simp only [pack_length,he]
    have := mat g.edge hc
    have hV := nat_length g.V
    have hk' := nat_length g.k
    have ht' := nat_length 1
    omega
  · change t ≤ k at hk
    have hp : 1 ≤ k*k := Nat.mul_pos (ht.trans hk) (ht.trans hk)
    have hc := (graph_cap ht hk hp (H := H) hb).2
    change (pack [natBits 5,natBits k,CliqueProgram.matrix e]).length ≤ _
    simp only [pack_length,he]
    have := mat e hc
    have hk' := nat_length k
    have ht' := nat_length 5
    have hh := Nat.le_mul_of_pos_right k (ht.trans hk)
    omega

-- uses: source_length pack_length nat_length
theorem input_length {s : Source} (hs : Admissible s) (ht : 1 ≤ t) (hk : t ≤ s.k)
    (htH : t ≤ H) (hb : 24 * (s.x / t) ≤ H) :
    (input s t H).length + 1 ≤ 2^(20*H) ∧ (padded s t H).length + 1 ≤ 2^(20*H) := by
  have hs' := source_length hs ht hk htH hb
  have h₀ := nat_length t
  have h₁ := nat_length H
  have hH := Nat.lt_two_pow_self (n := H)
  have h₄ : 2^H ≤ (2^H)^4 := by
    simpa using Nat.pow_le_pow_right (show 0 < 2^H by positivity) (show 1 ≤ 4 by decide)
  have h₂ : 16384*(2^H)^4 ≤ 2^(20*H) := by
    rw [← Nat.pow_mul,show 16384 = 2^14 by norm_num,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : (input s t H).length ≤ 4096*(2^H)^4 + 2*t + 2*H + 3 := by
    simp only [input,pack_length, show (pack []).length = 0 by rfl]
    omega
  have hpad : (padded s t H).length = 2*(input s t H).length + 1 + 2^H := by
    simp only [padded,frame,List.length_append,List.length_replicate,List.length_cons]
    omega
  omega

def budget (C d D e : ℕ) := 6*C + D + 56 + 20*(d+e+1)

-- uses:
theorem time_bound (C d D e n m : ℕ) (hH : 1 ≤ H)
    (hn : n+1 ≤ 2^(20*H)) (hm : m+1 ≤ 2^(20*H)) :
    6*((C : ℝ)*(n+1 : ℝ)^d) + 3*n + 32*(2 : ℝ)^H + 20 + m + 1 + D*(m+1 : ℝ)^e ≤
      (2 : ℝ) ^ ((budget C d D e : ℝ)*H) := by
  let B : ℝ := 2^(20*H)
  let p := d+e+1
  let A := 6*C+D+56
  have h1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have h : B ≤ B^p := by
    simpa using pow_le_pow_right₀ h1 (show 1 ≤ p by unfold p; omega)
  have h1p := h1.trans h
  have h2 : (2 : ℝ)^H ≤ B^p :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show H ≤ 20*H by omega)).trans h
  have hn' : (n : ℝ) + 1 ≤ B := by unfold B; exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ B := by unfold B; exact_mod_cast hm
  have hC := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hn' d).trans
      (pow_le_pow_right₀ h1 (show d ≤ p by unfold p; omega))) (Nat.cast_nonneg C)
  have hD := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hm' e).trans
      (pow_le_pow_right₀ h1 (show e ≤ p by unfold p; omega))) (Nat.cast_nonneg D)
  calc
    _ ≤ (A : ℝ) * B^p := by
      unfold A
      push_cast
      linarith only [hC,hD,h2,h1p,hn'.trans h,hm'.trans h]
    _ ≤ (2 : ℝ)^(A*H) * B^p := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := A)).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right A hH))
    _ = _ := by
      rw [← Nat.cast_mul,Real.rpow_natCast]
      unfold B
      rw [← pow_mul,← pow_add]
      congr 1
      unfold budget A p
      ring

-- uses: program_input sat_correct clique_correct grid_correct
theorem program_correct {s : Source} (hs : Admissible s) (ht : 1 ≤ t) (hk : t ≤ s.k)
    (htH : t ≤ H) (hb : 24 * (s.x / t) ≤ H) :
    Correct s t H (program (padded s t H)) := by
  obtain ⟨hp,hy⟩ := program_input s htH
  rw [hp]
  rcases hs with ⟨q,rfl⟩ | ⟨g,rfl,hv⟩ | ⟨k,e,rfl⟩
  · exact sat_correct q ht hk htH hb hy
  · exact clique_correct g ht hk hv htH hb hy
  · exact grid_correct e ht hk htH hb hy

-- uses: program_fp fieldAt_fp fieldAt_pack runs_of_fp Runs.padEncoded Runs.comp Runs.mono input_length time_bound program_correct
theorem uniform : ∃ (P : Machine) (C : ℕ), 24 ≤ C ∧ ∀ s : Source, Admissible s →
    ∀ t H : ℕ, 1 ≤ t → t ≤ s.k → t ≤ H → 24 * (s.x / t) ≤ H →
    ∃ w, Runs P (input s t H) w ((2 : ℝ) ^ ((C : ℝ)*H)) ∧ Correct s t H w := by
  obtain ⟨M,C,d,hM⟩ := runs_of_fp (fieldAt_fp id_mem_FP (UnaryFn.const 2))
  obtain ⟨N,D,e,hN⟩ := runs_of_fp program_fp
  refine ⟨compose (padMachine M) N,budget C d D e,by unfold budget; omega,?_⟩
  intro s hs t H ht hk htH hb
  obtain ⟨hn,hm⟩ := input_length hs ht hk htH hb
  have h : Runs M (input s t H) (natBits H) (C * ((input s t H).length+1 : ℝ)^d) := by
    have he : fieldAt (input s t H) 2 = natBits H := by
      exact fieldAt_pack [s.bits,natBits t,natBits H] 2 (by simp)
    rw [← he]
    exact hM _
  have r := h.padEncoded.comp (hN (padded s t H))
  exact ⟨_,r.mono (time_bound C d D e _ _ (ht.trans htH) hn hm),
    program_correct hs ht hk htH hb⟩

end SantaClaus.EqualityMachine

namespace SantaClaus

/-- Stop before amplification to reuse the same grouped equality instance. -/
-- uses: EqualityMachine.uniform
theorem groupEquality :
    ∃ (P : Machine) (C : ℕ), 0 < C ∧ ∀ s : Source,
      ((∃ g : CliqueInput, s = .clique g ∧ 2 ≤ g.k ∧ g.k ≤ g.V) ∨
       (∃ q, s = .sat q)) → ∀ t H : ℕ, 1 ≤ t → t ≤ s.k → t ≤ H →
      (C : ℝ) * (s.x / t) ≤ H →
      ∃ w, Runs P (pack [s.bits, natBits t, natBits H]) w ((2 : ℝ) ^ ((C : ℝ) * H)) ∧
        ((w = [] ∧ ¬s.yes) ∨ ∃ x : GapSource, w = gapBits x ∧ GapValid x ∧
          x.H = H ∧ x.d = 3 ∧ x.K ≤ t ^ (if s.a = 3 then 1 else 2 : ℕ) ∧
          (gapYes x ↔ s.yes)) := by
  obtain ⟨P,C,hC,h⟩ := EqualityMachine.uniform
  refine ⟨P,C,by omega,?_⟩
  intro s hs t H ht hk htH hb
  have ha : EqualityMachine.Admissible s := by
    rcases hs with ⟨g,rfl,_,hv⟩ | ⟨q,rfl⟩
    · exact Or.inr (Or.inl ⟨g,rfl,hv⟩)
    · exact Or.inl ⟨q,rfl⟩
  apply h s ha t H ht hk htH
  rcases le_total 0 (s.x / t) with hp | hp
  · exact (mul_le_mul_of_nonneg_right (show (24 : ℝ) ≤ C by exact_mod_cast hC) hp).trans hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp).trans (Nat.cast_nonneg H)

end SantaClaus
