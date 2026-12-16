import SantaClaus.Hardness.ScanBounds
import SantaClaus.Applications.MinRandomContracts
import Algorithms.SC.TrialRace

/-! Deterministic first-passing search followed by a single randomized test. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

variable {K : ℕ} {g : ℕ → ℕ} {M : RandomMachine} {check : Word → Bool} {α : ℕ → ℝ}

def scanPacket (M : RandomMachine) (check : Word → Bool) (p : ScanInput) (w : Word) :=
  ∃ (v : Word) (T : ℕ), w = pack [v,List.replicate T true] ∧
    TrialClaim M check (satYes p.1) v T

-- uses: scanFilter Poly.skipEmpty Poly.bind
theorem randomFilter (hK : 1 ≤ K) (he : ScanEvaluator g)
    (h : Poly (fun p : {p : ScanInput // trialPass K g p} => scanWord p.val)
      (fun p => scanPacket M check p.val)) :
    Poly scanWord (fun p w => if trialPass K g p then scanPacket M check p w else w = []) := by
  let gate (p : ScanInput) := if trialPass K g p then scanWord p else []
  have hn (p : ScanInput) : gate p ≠ [] ↔ trialPass K g p := by
    by_cases hp : trialPass K g p <;> simp [gate,hp,scanWord,searchInput]
  have run : Poly gate (fun p w =>
      if gate p = [] then w = [] else scanPacket M check p w) := by
    apply Poly.skipEmpty (post := scanPacket M check)
    have eq : (fun p : {p : ScanInput // gate p ≠ []} => gate p.val) =
        fun p => scanWord p.val := funext fun p => ite_eq_left ((hn _).mp p.property)
    rw [eq]
    obtain ⟨R,A,d,hR⟩ := h
    exact ⟨R,A,d,fun p => hR ⟨p.val,(hn _).mp p.property⟩⟩
  apply (scanFilter he hK).bind
  let F := {p : ScanInput × Word // p.2 = gate p.1}
  have eq : (fun p : F => p.val.2) = fun p => gate p.val.1 := funext fun p => p.property
  rw [eq]
  apply (run.pull (fun p : F => p.val.1)).map
  intro p w hw
  by_cases hpass : trialPass K g p.val.1
  · rw [ite_eq_left hpass]
    rwa [ite_eq_right ((hn _).mpr hpass)] at hw
  · rw [ite_eq_right hpass]
    rwa [ite_eq_left (not_not.mp (mt (hn _).mp hpass))] at hw

-- uses: scanTime_bound
theorem randomScanTime {L y N K m : ℕ} (A d C e : ℕ)
    (hL : L ≤ 128*(N+1)^2) (hy : 2 ≤ y) (hK : 1 ≤ K)
    (hp : ScanPass K N y m) :
    let S := searchTime L y (A * ((L : ℝ) + y + 1)^d)
    C * ((L : ℝ) + S + 1)^e ≤
      ((C*(2*(1549 + 2*A*514^d))^e : ℕ) : ℝ) * (y : ℝ)^((8*d+9)*e) := by
  dsimp only
  have hb := scanTime_bound A d hL hy hK hp
  have lower : (L : ℝ) + 1 ≤ searchTime L y (A * ((L : ℝ) + y + 1)^d) := by
    have hy' : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    unfold searchTime
    have hmul := le_mul_of_one_le_left
      (by positivity : 0 ≤ 3 * ((L : ℝ) + y + 1) + 2*(A * ((L : ℝ) + y + 1)^d) + 4) hy'
    linarith [show 0 ≤ (A : ℝ) * ((L : ℝ) + y + 1)^d by positivity,
      Nat.cast_nonneg (α := ℝ) L]
  have both : (L : ℝ) + searchTime L y (A * ((L : ℝ) + y + 1)^d) + 1 ≤
      ((2*(1549 + 2*A*514^d) : ℕ) : ℝ) * (y : ℝ)^(8*d+9) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    linarith only [lower,hb]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by unfold searchTime; positivity) both e) (Nat.cast_nonneg C)).trans
  rw [mul_pow, ← pow_mul, ← mul_assoc, Nat.cast_mul C, Nat.cast_pow]

-- uses: randomFilter randomScanTime scanStop_spec sequentialSearch_runs randomTrial
theorem randomScan (hf : Factor α)
    (hp : ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n → α n ≤ ((n : ℝ)+1)^d)
    (hg : ∀ y : ℕ, 2 ≤ y → ScanEstimate (α y) (g y)) (hK : 1 ≤ K)
    (he : ScanEvaluator g) (hc : (fun w => [check w]) ∈ FP)
    (h : Poly (fun p : {p : ScanInput // trialPass K g p} => scanWord p.val)
      (fun p => scanPacket M check p.val)) :
    RandomSATTime (fun n => (firstCrossing α ((48 * (K : ℝ)) * n) : ℝ)) := by
  obtain ⟨R,A,d,hR⟩ := randomFilter hK he h
  obtain ⟨Z,C,e,hZ⟩ := randomTrial (sequentialSearch R) M hc
  let D := A * 2^d
  refine ⟨Z,C*(2*(1549 + 2*D*514^d))^e,(8*d+9)*e,?_⟩
  intro s
  let y := scanStop K (satSize s) g
  obtain ⟨hy,hle,pass,prev⟩ := scanStop_spec hf hp g hg K (satSize s) hK
  let T := D * ((satBits s).length + (y : ℝ) + 1)^d
  have step (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ y) :
      ∃ w, Runs R (searchInput (satBits s) i) w T ∧
        if trialPass K g (s,⟨i,hi⟩) then scanPacket M check (s,⟨i,hi⟩) w else w = [] := by
    let p : ScanInput := (s,⟨i,hi⟩)
    obtain ⟨w,hw,hw'⟩ := hR p
    refine ⟨w,hw.mono ?_,hw'⟩
    have hl : (scanWord p).length + 1 ≤ 2*((satBits s).length+y+1) := by
      simp [scanWord,p,searchInput]; omega
    have hl' : ((scanWord p).length : ℝ) + 1 ≤ 2*((satBits s).length + (y : ℝ) + 1) :=
      by exact_mod_cast hl
    unfold T D
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl' d) (by positivity)
  obtain ⟨w,hw,hw'⟩ := step y hy le_rfl
  rw [ite_eq_left (show trialPass K g (s,⟨y,hy⟩) from pass)] at hw'
  obtain ⟨v,t,rfl,hv⟩ := hw'
  have before : ∀ i, 2 ≤ i → i < y → Runs R (searchInput (satBits s) i) [] T := by
    intro i hi hi'
    obtain ⟨z,hz,heq⟩ := step i hi hi'.le
    rw [ite_eq_right (show ¬trialPass K g (s,⟨i,hi⟩) from prev i hi hi')] at heq
    rwa [heq] at hz
  have search := sequentialSearch_runs hy (by simp [pack,frame]) before hw
  obtain ⟨ht,hone⟩ := hZ (satBits s) (satYes s) v _ t search hv
  refine ⟨ht.mono ?_,hone⟩
  apply (randomScanTime D d C e (satBits_length s) hy hK pass).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) _) (by positivity)

end SantaClaus
