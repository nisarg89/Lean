import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFaceLP
import ArithmeticPrograms.Rational.RationalEntryOutputBits

/-! Complete input and output code lengths for the supported envy-free face witness. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval
open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding

def arithmeticBits (q : ℚ) : ℕ := q.num.natAbs.size+q.den.size

def faceProgramBound (B : ℕ) : ℕ := 1000*(B+4)^5

noncomputable def fractionalWitnessPolynomial : Polynomial ℕ :=
  7*Polynomial.X + 3*(512*(1000*(Polynomial.X+4)^5+1)^3)

theorem fractionalInput_bounds (I : FractionalInput) :
    I.n*I.m ≤ I.word.length ∧ arithmeticBits I.lo ≤ I.word.length ∧ arithmeticBits I.hi ≤ I.word.length ∧
    ∀ i g, arithmeticBits (I.values i g) ≤ I.word.length := by
  let c := fun i g => (rationalEntryBits (I.values i g)).length
  have htable : ∑ i, ∑ g, c i g ≤ I.word.length := by
    have hl := rationalTableBits_length I.values
    change (rationalTableBits I.values).length = ∑ i, ∑ g, c i g at hl
    simp only [FractionalInput.word,inputBits,rationalInstanceBits,List.length_append,hl]
    omega
  have hcard : I.n*I.m ≤ ∑ i, ∑ g, c i g := by
    calc
      _ = ∑ _i : Fin I.n, ∑ _g : Fin I.m, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ => by simp [c,rationalEntryBits_length]
  have hr (q : ℚ) := rationalEntryArithmeticBits_le_length q
  refine ⟨hcard.trans htable,?_,?_,?_⟩
  · exact (hr _).trans (by simp only [FractionalInput.word,inputBits,List.length_append]; omega)
  · exact (hr _).trans (by simp only [FractionalInput.word,inputBits,List.length_append]; omega)
  · intro i g
    apply (hr _).trans
    apply le_trans _ htable
    exact (Finset.single_le_sum (fun k _ => Nat.zero_le (c i k)) (Finset.mem_univ g)).trans
      (Finset.single_le_sum (fun k _ => Nat.zero_le (∑ t, c k t)) (Finset.mem_univ i))

theorem faceProgram_bits (I : FractionalInput) (hm : 0 < I.m) (J : Finset (QuotaRow I.n I.m)) :
    bitSize (encodeProgram (faceProgram I.lo I.hi I.values J)) ≤ faceProgramBound I.word.length := by
  classical
  let B := I.word.length
  let R := Fintype.card (EFRow I.n I.m)
  let N := I.n*I.m
  obtain ⟨hN,hlo,hhi,hv⟩ := fractionalInput_bounds I
  have hn : I.n ≤ B := (Nat.le_mul_of_pos_right _ hm).trans hN
  have hm' : I.m ≤ B := (Nat.le_mul_of_pos_left _ I.positive).trans hN
  have hR : R ≤ 10*(B+4)^2 := by
    change Fintype.card (EFRow I.n I.m) ≤ _
    simp only [EFRow,QuotaRow,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have hs : I.n*I.n ≤ B*B := Nat.mul_le_mul hn hn
    nlinarith only [hN,hn,hm',hs]
  let P := faceProgram I.lo I.hi I.values J
  have hneg (q : ℚ) : arithmeticBits (-q) = arithmeticBits q := by simp [arithmeticBits,Rat.neg_num,Rat.neg_den]
  have zc : arithmeticBits 0 ≤ 2 := by decide
  have oc : arithmeticBits 1 ≤ 2 := by decide
  have hq (r : QuotaRow I.n I.m) (j : Fin I.n × Fin I.m) : arithmeticBits (quotaCoeff r j) ≤ B+2 := by
    rcases r with ⟨i,g⟩ | ((g | g) | (i | i)) <;>
      simp only [quotaCoeff] <;> split_ifs <;> (try simp only [hneg]) <;> omega
  have hb (r : QuotaRow I.n I.m) : arithmeticBits (quotaRhs I.lo I.hi r) ≤ B+2 := by
    rcases r with ⟨i,g⟩ | ((g | g) | (i | i)) <;> simp only [quotaRhs,hneg] <;> dsimp [B] <;> omega
  have hA (r : EFRow I.n I.m) (j : Fin I.n × Fin I.m) : arithmeticBits (faceCoeff I.values J r j) ≤ B+2 := by
    rcases r with r | (r | ⟨i,k⟩)
    · exact hq r j
    · simp only [faceCoeff]; split_ifs <;> (try simp only [hneg]) <;> first | apply hq | omega
    · simp only [faceCoeff]
      split_ifs <;> (try simp only [sub_self,sub_zero,zero_sub,hneg]) <;> first | omega | exact (hv _ _).trans (by dsimp [B]; omega)
  have hright (r : EFRow I.n I.m) : arithmeticBits (faceRight I.lo I.hi J r) ≤ B+2 := by
    rcases r with r | (r | ⟨i,k⟩)
    · exact hb r
    · simp only [faceRight]; split_ifs <;> (try simp only [hneg]) <;> first | apply hb | omega
    · exact zc.trans (by omega)
  have bits (q : ℚ) (h : arithmeticBits q ≤ B+2) : bitSize (encodeRational q) ≤ B+6 := by
    have := Lax109476Proofs.EncodingSize.rational_size_upper q
    unfold arithmeticBits at h
    omega
  have a (i) (j) : bitSize (encodeRational (P.A i j)) ≤ B+6 := bits _ (hA _ _)
  have b (i) : bitSize (encodeRational (P.b i)) ≤ B+6 := bits _ (hright _)
  have c (j) : bitSize (encodeRational (P.c j)) ≤ B+6 := bits _ (zc.trans (by omega))
  have bound {d : ℕ} (f : Fin d → ℕ) (U : ℕ) (hf : ∀ j, f j ≤ U) : ∑ j, f j ≤ d*U := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun j _ => hf j)
  have Am := bound _ (N*(B+6)) (fun i => bound _ _ (a i))
  have Bm := bound _ _ b
  have Cm := bound _ _ c
  change bitSize (encodeProgram P) ≤ _
  rw [Lax109476Proofs.EncodingSize.program_size]
  change R.size+N.size+2+_+_+_ ≤ _
  have hsizeR : R.size ≤ R := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsizeN : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  change N ≤ B at hN
  have h1 : R*(N*(B+6)) ≤ (10*(B+4)^2)*(B*(B+6)) := Nat.mul_le_mul hR (Nat.mul_le_mul hN (Nat.le_refl (B+6)))
  have h2 : R*(B+6) ≤ (10*(B+4)^2)*(B+6) := Nat.mul_le_mul hR (Nat.le_refl (B+6))
  have h3 : N*(B+6) ≤ B*(B+6) := Nat.mul_le_mul hN (Nat.le_refl (B+6))
  change (∑ i, ∑ j, bitSize (encodeRational (P.A i j))) ≤ R*(N*(B+6)) at Am
  change (∑ i, bitSize (encodeRational (P.b i))) ≤ R*(B+6) at Bm
  change (∑ j, bitSize (encodeRational (P.c j))) ≤ N*(B+6) at Cm
  change N≤B at hN
  dsimp only [faceProgramBound]
  change _ ≤ 1000*(B+4)^5
  calc
    _ ≤ 10*(B+4)^2+B+2+10*(B+4)^2*(B*(B+6))+10*(B+4)^2*(B+6)+B*(B+6) := by
      omega
    _ ≤ _ := by
      nlinarith only [Nat.zero_le (B^5),Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2),Nat.zero_le B]

theorem fractionalOutput_bits {n m : ℕ} (x : Fin n → Fin m → ℚ) :
    (fractionalOutput x).length ≤ 7*(n*m) + 3*bitSize (encodeVector (flat x)) := by
  have hr (i : Fin n) (g : Fin m) : (rationalEntryBits (x i g)).length ≤
      7+3*bitSize (encodeRational (x i g)) := by
    have h := rationalEntryBits_length_le_arithmetic (x i g)
    have s := (Lax109476Proofs.EncodingSize.rational_size_bounds (x i g)).2
    omega
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun g _ => hr i g)
  have hf : bitSize (encodeVector (flat x)) = ∑ i, ∑ g, bitSize (encodeRational (x i g)) := by
    rw [Lax109476Proofs.EncodingSize.vector_size,← finProdFinEquiv.sum_comp
      (fun j : Fin (n*m) => bitSize (encodeRational (flat x j)))]
    simp [flat,Fintype.sum_prod_type]
  rw [fractionalOutput,rationalTableBits_length,hf]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  change (∑ i,∑ g,(rationalEntryBits (x i g)).length) ≤ _
  linarith only [hs]

theorem rational_on_supported_face (I : FractionalInput) (x : Fin I.n → Fin I.m → ℝ)
    (hx : SupportedEF I.lo I.hi (toReal I.values) x) :
    ∃ y : Fin I.n → Fin I.m → ℚ,
      SupportedEF I.lo I.hi (toReal I.values) (toReal y) ∧
      (fractionalOutput y).length ≤ fractionalWitnessPolynomial.eval I.word.length := by
  classical
  let J := Finset.univ.filter fun r : QuotaRow I.n I.m =>
    quotaRow r x = quotaRhs (I.lo:ℝ) (I.hi:ℝ) r
  obtain ⟨hx,hef,w,hw⟩ := hx
  let P := faceProgram I.lo I.hi I.values J
  have hfe : Lax109476.LinearProgram.PrimalFeasible (Lax109476.RationalCertificates.toReal P) (flat x) :=
    (faceProgram_feasible _ _ _ _ _).2 ⟨hx,fun r hr => (Finset.mem_filter.mp hr).2,hef⟩
  obtain ⟨z,hz,hbits⟩ := small_feasible_vector P ⟨_,hfe⟩
  let y := fun (i : Fin I.n) (g : Fin I.m) => z (finProdFinEquiv (i,g))
  have hflat : flat y = z := by
    funext j
    exact congrArg z (finProdFinEquiv.apply_symm_apply j)
  have hreal : flat (toReal y) = Lax109476.RationalCertificates.realVector z := by
    funext j
    exact congrArg (fun q : ℚ => (q:ℝ)) (congrFun hflat j)
  obtain ⟨hfy,hyface,hyef⟩ := (faceProgram_feasible _ _ _ J (toReal y)).1 (by rw [hreal]; exact hz)
  have hwy := support_on_face I.lo I.hi (toReal I.values) x (toReal y) w hx hfy hw
    (fun r hr => hyface r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩))
  refine ⟨y,⟨hfy,hyef,w,hwy⟩,?_⟩
  by_cases hm : 0 < I.m
  · have hp := faceProgram_bits I hm J
    have hvec := fractionalOutput_bits y
    rw [hflat] at hvec
    have hN := (fractionalInput_bounds I).1
    have hb : bitSize (encodeVector z) ≤ 512*(faceProgramBound I.word.length+1)^3 :=
      hbits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) _))
    simp only [fractionalWitnessPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    exact hvec.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hN) (Nat.mul_le_mul_left _ hb))
  · letI : IsEmpty (Fin I.m) := ⟨fun g => by have := g.isLt; omega⟩
    have hempty : (fractionalOutput y).length = 0 := by
      simp [fractionalOutput,rationalTableBits_length,tableEntryCost]
    rw [hempty]
    exact Nat.zero_le _

end FairDivision.FE.MixedManna.Interval
