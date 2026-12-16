import SantaClaus.Gap.WireRoute

/-! Numerically indexed square blocks for equality instances. -/
noncomputable section
namespace SantaClaus.GridBlock

def pair (w a b : ℕ) := b+w*a
def tri (w a b c : ℕ) := pair w (pair w a b) c
def fst (w x : ℕ) := x/w/w
def snd (w x : ℕ) := x/w%w
def origin (w x y : ℕ) := pair w (fst w x) (fst w y)
def relay (w x y : ℕ) := pair w (snd w x) (snd w y)
def cell (w x y : ℕ) := pair w (x%w) (y%w)

def axis (w : ℕ) (digit : ℕ → ℕ) (i z : ℕ) :=
  if i < w^2 then tri w (digit i) (z/w) (z%w)
  else tri w (z/w) (digit (i-w^2)) (z%w)

variable {w i j k x y a b : ℕ}

theorem pack_lt {n : ℕ} (ha : a < n) (hb : b < w) : pair w a b < n*w := by
  have he := Nat.mul_le_mul_left w (show a+1 ≤ n from ha)
  rw [Nat.mul_succ, Nat.mul_comm w n] at he
  unfold pair
  omega

theorem high (a : ℕ) (hb : b < w) : pair w a b / w = a := by
  rw [pair,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hb,zero_add]

theorem low (a : ℕ) (hb : b < w) : pair w a b % w = b := by
  rw [pair,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]

theorem split (hw : 0 < w) (x : ℕ) : pair w (x/w) (x%w) = x := by
  exact Nat.mod_add_div x w

theorem upper (hw : 0 < w) (hx : x < w^2) : x/w < w := by
  exact (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [← sq])

theorem square (ha : a < w) (hb : b < w) : pair w a b < w^2 := by
  rw [sq]; exact pack_lt ha hb

private theorem cube (ha : a < w) (hb : b < w) (hc : k < w) : tri w a b k < w^3 := by
  rw [pow_succ]
  exact pack_lt (square ha hb) hc

theorem bounds (hw : 0 < w) (hx : x < w^3) (hy : y < w^3) :
    origin w x y < w^2 ∧ relay w x y < w^2 ∧ cell w x y < w^2 := by
  have htop (a : ℕ) (ha : a < w^3) : fst w a < w := by
    apply upper hw
    rw [Nat.div_lt_iff_lt_mul hw, ← pow_succ]
    exact ha
  exact ⟨square (htop x hx) (htop y hy),square (Nat.mod_lt _ hw) (Nat.mod_lt _ hw),
    square (Nat.mod_lt _ hw) (Nat.mod_lt _ hw)⟩

theorem realize (hw : 0 < w) (hi : i < w^2) (hj : j < w^2) (hk : k < w^2) :
    ∃ x < w^3, ∃ y < w^3,
      origin w x y = i ∧ relay w x y = j ∧ cell w x y = k := by
  refine ⟨tri w (i/w) (j/w) (k/w),cube (upper hw hi) (upper hw hj) (upper hw hk),
    tri w (i%w) (j%w) (k%w),cube (Nat.mod_lt _ hw) (Nat.mod_lt _ hw) (Nat.mod_lt _ hw),?_⟩
  simp only [origin,relay,cell,fst,snd,tri,high _ (upper hw hk),high _ (upper hw hj),
    high _ (Nat.mod_lt _ hw),low _ (upper hw hk),low _ (upper hw hj),
    low _ (Nat.mod_lt _ hw),split hw,and_self]

theorem axis_lt (hw : 0 < w) {f : ℕ → ℕ} (hf : ∀ a < w^2, f a < w)
    (hi : i < 2*w^2) (hx : x < w^2) : axis w f i x < w^3 := by
  unfold axis
  split
  · exact cube (hf _ (by omega)) (upper hw hx) (Nat.mod_lt _ hw)
  · exact cube (upper hw hx) (hf _ (by omega)) (Nat.mod_lt _ hw)

theorem axis_inj (hw : 0 < w) {f : ℕ → ℕ} (hf : ∀ a < w^2, f a < w)
    (hi : i < 2*w^2) (hx : x < w^2) (hy : y < w^2) (he : axis w f i x = axis w f i y) :
    x = y := by
  have he₁ := congrArg (fun v => v/w) he
  have he₂ := congrArg (fun v => v%w) he
  have hl : x%w = y%w := by
    unfold axis at he₂
    split at he₂ <;> simpa only [tri,low _ (Nat.mod_lt _ hw)] using he₂
  have hu : x/w = y/w := by
    unfold axis at he₁
    split at he₁
    · simp only [tri,high _ (Nat.mod_lt _ hw)] at he₁
      simpa only [low _ (upper hw hx),low _ (upper hw hy)] using congrArg (fun t => t%w) he₁
    · have hlt := hf (i-w^2) (by omega)
      simp only [tri,high _ (Nat.mod_lt _ hw)] at he₁
      simpa only [high _ hlt] using congrArg (fun t => t/w) he₁
  exact (split hw x).symm.trans ((congrArg₂ (pair w) hu hl).trans (split hw y))

theorem axis_hit (hw : 0 < w) {f : ℕ → ℕ} (hx : x < w^3)
    (he : (i < w^2 ∧ f i = fst w x) ∨ (w^2 ≤ i ∧ f (i-w^2) = snd w x)) :
    ∃ k < w^2, axis w f i k = x := by
  have ht : fst w x < w := by
    apply upper hw
    rw [Nat.div_lt_iff_lt_mul hw,← pow_succ]
    exact hx
  have hm : snd w x < w := Nat.mod_lt _ hw
  have hl : x%w < w := Nat.mod_lt _ hw
  have full : tri w (fst w x) (snd w x) (x%w) = x := by
    rw [tri,fst,snd,split hw,split hw]
  rcases he with ⟨hi,hf⟩|⟨hi,hf⟩
  · exact ⟨pair w (snd w x) (x%w),square hm hl,by
      rw [axis,ite_eq_left hi,hf,high _ hl,low _ hl,full]⟩
  · exact ⟨pair w (fst w x) (x%w),square ht hl,by
      rw [axis,ite_eq_right (not_lt.mpr hi),hf,high _ hl,low _ hl,full]⟩

end SantaClaus.GridBlock
