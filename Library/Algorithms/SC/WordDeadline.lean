import Algorithms.SC.DriverBound

/-! Deterministic deadlines for a word driver whose calls draw fresh blocks of bits. -/
namespace SantaClaus
noncomputable section

variable {P : RandomMachine} {M : Machine} {n k t : ℕ} {x y tail : Word}

def stopsBy (c : Config P) (n : ℕ) : Prop :=
  ∀ w : Word, n ≤ w.length → (w.foldl advance c).state = none

theorem DriverPath.stops {c u : Config P} (h : DriverPath c u n) (hu : stopsBy u t) :
    stopsBy c (n+t) := by
  induction h with
  | refl =>
    intro w hw
    exact hu w (by omega)
  | step _ he _ ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons b w =>
      rw [List.foldl_cons,he]
      rw [List.length_cons] at hw
      exact ih hu w (by omega)

-- uses: DrawController.trial drawValue_lt
theorem stopsBy_bits {Q K : Type} [Fintype Q] [Fintype K]
    (D : DrawController Q K) (q : Q) (s : K → Word) (r : Word)
    (hr : ∀ j < 2^k, stopsBy (D.returned q s r (2^k) j) t) :
    stopsBy (D.call q s r (2^k)) (drawClock (2^k) + t) := by
  intro w hw
  let u := Nat.clog 2 (2^k)
  have hc : u = k := Nat.clog_pow 2 k Nat.one_lt_two
  change u + (u+2) + t ≤ w.length at hw
  have hfun (l : Word) (m : ℕ) (hm : l.length = m) :
      ∃ b : Fin m → Bool, l = List.ofFn b := by
    subst m
    exact ⟨l.get,(List.ofFn_get l).symm⟩
  obtain ⟨b,hb⟩ := hfun (w.take u) u (by rw [List.length_take]; omega)
  let pad := (w.drop u).take (u+2)
  let rest := (w.drop u).drop (u+2)
  have hp : pad.length = u+2 := by unfold pad; rw [List.length_take,List.length_drop]; omega
  have hl : t ≤ rest.length := by unfold rest; rw [List.length_drop,List.length_drop]; omega
  have he : w = (List.ofFn b ++ pad) ++ rest := by
    rw [← hb,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hj : drawValue b < 2^k := (drawValue_lt b).trans_le (by rw [hc])
  rw [he,List.foldl_append,D.trial q s r (by positivity) b pad hp,
    ite_eq_right (not_le.mpr hj)]
  exact hr _ hj rest hl

def WordDeadline (M : Machine) (x : Word) (n : ℕ) : Prop :=
  stopsBy (startWord M x) n

theorem WordDeadline.mono (h : WordDeadline M x n) (hle : n ≤ t) : WordDeadline M x t := by
  exact fun b hb => h b (hle.trans hb)

-- uses: DriverPath.stops DriverPath.trans dispatch_path finish_path advance_of_halted
theorem WordDeadline.finish (h : wordComplete M x (driverFinish y) n) :
    WordDeadline M x (finishCost x y n) := by
  have hf : stopsBy (finishedWord M y) 0 := by
    intro w _
    induction w with
    | nil => rfl
    | cons b w ih => rw [List.foldl_cons,advance_of_halted (show (finishedWord M y).state = none from rfl),ih (Nat.zero_le _)]
  exact ((dispatch_path M _ _ n h.1 h.2).trans (finish_path M y)).stops hf

-- uses: DriverPath.stops DriverPath.trans dispatch_path ask_path stopsBy_bits reply_path
theorem WordDeadline.ask (h : wordComplete M x (driverAsk (2^k) tail) n)
    (hr : ∀ j < 2^k, WordDeadline M (driverReply j tail) t) :
    WordDeadline M x (requestCost x tail (2^k) n + (drawClock (2^k) + (k + 2*k + 4 + t))) := by
  have hd : 0 < 2^k := by positivity
  apply ((dispatch_path M _ _ n h.1 h.2).trans (ask_path M hd tail)).stops
  apply stopsBy_bits
  intro j hj
  have hb : (natBits j).length ≤ k := by
    rw [natBits,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hj
  apply (DriverPath.mono (reply_path M hd j tail) (m := k + 2*k + 4) ?_).stops
  · exact hr j hj
  · rw [Nat.clog_pow _ _ Nat.one_lt_two]
    omega

-- uses: startWord_eq
theorem WordDeadline.halts {T : ℝ} (h : WordDeadline M x n) (hle : (n : ℝ) ≤ T) :
    HaltsBy (wordController M).machine x T := by
  refine ⟨n,hle,fun b => ?_⟩
  have he := h (List.ofFn b) (by simp)
  rw [← startWord_eq] at he
  exact he

end
end SantaClaus
