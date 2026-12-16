import SantaClaus.Algorithm.Rates
import SantaClaus.Algorithm.SelectionSize
import SantaClaus.Appendix.GridSearch

/-! The LP padding is sufficient and the input uses polynomially many bits. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

def exchangeExponent (n h : ℕ) := roundsLog n * h + 1

theorem exchange_pad_range (s : ExchangeInput) :
    Layout.count s.I.n s.h ≤ 2^(exchangeExponent s.I.n s.h) ∧
    2^(exchangeExponent s.I.n s.h) ≤ s.I.n^(4*s.h) := by
  have hn := s.hn
  obtain ⟨_,_,_,hl,hL⟩ := roundsLog_bounds (n := s.I.n) (by omega)
  have hlo : s.I.n ≤ 2 ^ roundsLog s.I.n := by omega
  have hhi : 2 ^ roundsLog s.I.n ≤ s.I.n ^ 3 := by
    have hc := Nat.pow_pred_clog_lt_self Nat.one_lt_two (show 1 < 2*s.I.n by omega)
    rw [← roundsLog_eq] at hc
    calc
      _ = 2 ^ (roundsLog s.I.n).pred * 2 := by
        rw [← pow_succ]; exact congrArg (fun k : ℕ => 2^k) (Nat.succ_pred_eq_of_pos hl).symm
      _ ≤ 2*s.I.n*2 := by omega
      _ ≤ _ := by
        rw [pow_succ]
        have h₂ := Nat.pow_le_pow_left hn 2
        nlinarith
  rw [exchangeExponent, pow_succ, pow_mul]
  constructor
  · have ht := Layout.count_bound s.I.n s.h hn
    have hm := Nat.pow_le_pow_left hlo s.h
    omega
  · have hk := Nat.le_self_pow (Nat.ne_of_gt (show 0 < s.h from s.depth.1)) s.I.n
    calc
      _ ≤ (s.I.n^3)^s.h * s.I.n^s.h :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hhi _) (hn.trans hk)
      _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem exchange_length_bound (s : ExchangeInput) :
    (exchangeBits s).length ≤ 128 * (bits s.I + 1)^2 := by
  have hnat (k : ℕ) : (natBits k).length ≤ k := by
    rw [natBits, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self)
  have htab {n : ℕ} (f : Fin n → Word) (b : ℕ) (hf : ∀ i, (f i).length ≤ b) :
      (tab f).length ≤ n * (2*b+1) := by
    have ht := emitted_length_bound (List.ofFn f) frame (2*b+1) (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      have hi := hf i
      simp only [frame, List.length_append, List.length_replicate, List.length_cons]
      omega)
    rw [List.length_ofFn] at ht
    rw [tab,pack,List.flatMap_def]
    exact ht
  have hout : (out s.I s.M).length ≤ s.I.m * (2*s.I.n + 1) := by
    apply htab
    intro g
    apply le_trans (hnat _)
    cases s.M g with
    | none => exact Nat.zero_le _
    | some i => exact i.isLt
  have hset : (setBitsSC s.R).length ≤ s.I.n * (2*1 + 1) :=
    htab _ 1 (fun _ => le_rfl)
  have hh := (hnat s.h).trans s.depth.2
  rw [roundsLog_eq] at hh
  have hb := hh.trans (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)
  have plen (x : Word) (xs : List Word) :
      (pack (x :: xs)).length = 2*x.length + 1 + (pack xs).length := by
    simp only [pack,List.flatMap_cons,List.length_append,frame,List.length_replicate,
      List.length_cons]
    omega
  obtain ⟨hm,hn⟩ := Capped.dimensions s.I
  have hml := Nat.mul_le_mul hm
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1)
  have henc : (encode s.I).length = bits s.I := rfl
  simp only [exchangeBits, request, plen, show (pack []).length = 0 by rfl, henc]
  nlinarith

end SantaClaus
