import Algorithms.SC.TrialRace
import SantaClaus.Applications.MinSAT
import SantaClaus.Applications.MinRandomBuilder
import SantaClaus.Applications.MinRandomContracts

/-! A deterministic constructor followed by the fixed-deadline random test.
The Clique endpoint is measured by vertex count, including when k > V. -/
noncomputable section
namespace SantaClaus.MinGroup
open Complexity
variable {d B : ℕ} {f : ℕ → ℝ} {good : Source → ℕ → ℕ → Prop}

-- uses: EqualityMachine.matrix_length EqualityMachine.pack_length EqualityMachine.nat_length
theorem graphPolynomial {F : ℕ → ℕ} (hF : Computable F) (r C e : ℕ) :
    ∃ (U : ℕ → ℕ) (v : ℕ), Computable U ∧ ∀ G : CliqueInput,
      (C:ℝ)*((cliqueBits G).length + (F G.k:ℝ)*((cliqueBits G).length+1:ℝ)^r + 1)^e ≤
        (U G.k:ℝ) * (G.V+1:ℝ)^v := by
  let L := fun k : ℕ => 16*(k+1)
  let D := fun k : ℕ => (F k+1)*L k^(r+1)
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hL : Computable L := Primrec.nat_mul.to_comp.comp (Computable.const _)
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const _))
  have hD : Computable D := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp hF (Computable.const _))
    (pow.to_comp.comp hL (Computable.const _))
  refine ⟨fun k => C * D k ^ e,2*(r+1)*e,Primrec.nat_mul.to_comp.comp (Computable.const C)
    (pow.to_comp.comp hD (Computable.const e)),?_⟩
  intro G
  let b := (cliqueBits G).length
  let q : ℝ := G.V+1
  have len : (b:ℝ)+1 ≤ L G.k * q^2 := by
    unfold q
    have bound : b+1 ≤ L G.k * (G.V+1)^2 := by
      change (pack [natBits G.V,natBits G.k,CliqueProgram.matrix G.edge]).length+1 ≤
        16*(G.k+1)*(G.V+1)^2
      simp only [EqualityMachine.pack_length,EqualityMachine.matrix_length,
        show (pack []).length = 0 by rfl]
      nlinarith [EqualityMachine.nat_length G.V,EqualityMachine.nat_length G.k,
        Nat.zero_le (G.k * G.V^2),Nat.zero_le (G.k * G.V)]
    exact_mod_cast bound
  have one : 1 ≤ (b:ℝ)+1 := by simp
  have raw : (b:ℝ) + (F G.k:ℝ)*((b:ℝ)+1)^r + 1 ≤ (D G.k:ℝ)*q^(2*(r+1)) := by
    calc
      _ = (F G.k:ℝ)*(b+1:ℝ)^r + ((b:ℝ)+1) := by ring
      _ ≤ (F G.k:ℝ)*(b+1:ℝ)^(r+1) + (b+1:ℝ)^(r+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (Nat.le_succ r))
          (Nat.cast_nonneg _)) (le_self_pow₀ one (by omega))
      _ = ((F G.k:ℝ)+1)*(b+1:ℝ)^(r+1) := by ring
      _ ≤ ((F G.k:ℝ)+1)*(L G.k*q^2)^(r+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) len _) (by positivity)
      _ = _ := by
        unfold D
        push_cast
        rw [mul_pow,pow_mul,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) raw e)
    (Nat.cast_nonneg C)).trans
  change (C:ℝ)*((D G.k:ℝ)*q^(2*(r+1)))^e ≤ (↑(C*D G.k^e):ℝ)*q^(2*(r+1)*e)
  conv_rhs => lhs; rw [Nat.cast_mul,Nat.cast_pow]
  rw [mul_pow,← pow_mul]
  exact le_of_eq (mul_assoc _ _ _).symm

theorem prepareTrial {X : Type} {T : Scale X} {raw : X → Word}
    {s : X → Source} {t H : X → ℕ} {yes : X → Prop}
    {P : Machine} {K : ℕ} {M : RandomMachine} {check : Word → Bool}
    (prep : T.Call raw (fun x => EqualityMachine.input (s x) (t x) (H x)))
    (small : T.Small (fun x => (2:ℝ)^((K:ℝ)*H x)))
    (valid : ∀ x, Allowed (s x) d (t x) (H x) ∧ good (s x) (t x) (H x))
    (equiv : ∀ x, (s x).yes ↔ yes x)
    (alg : ∀ (s : Source) (t H : ℕ), Allowed s d t H → good s t H →
      ∃ w u, Runs P (EqualityMachine.input s t H) (pack [w,List.replicate u true])
        ((2:ℝ)^((K:ℝ)*H)) ∧ TrialClaim M check s.yes w u) :
    ∃ (w : X → Word) (u : X → ℕ),
      T.Call raw (fun x => pack [w x,List.replicate (u x) true]) ∧
      ∀ x, TrialClaim M check (yes x) (w x) (u x) := by
  choose w u run claim using fun x => alg _ _ _ (valid x).1 (valid x).2
  refine ⟨w,u,prep.trans ⟨P,_,small,run⟩,?_⟩
  intro x
  rw [← equiv x]
  exact claim x

-- uses: graphPolynomial prepareTrial cliquePlan randomTrial
theorem randomClique (hd : d ≤ 3) (reserve : CliqueReserve good) (alg : Trials d good) :
    RandomCliqueFPT := by
  obtain ⟨P,K,M,check,hc,run⟩ := alg
  obtain ⟨H,T,clock,prep,small,valid⟩ := cliquePlan hd reserve K
  obtain ⟨w,u,call,claim⟩ := prepareTrial prep small valid Trial.graph_yes run
  obtain ⟨B,F,r,hF,hb⟩ := clock _ call
  obtain ⟨N,U,e,test⟩ := randomTrial B M (check := check) hc
  obtain ⟨V,v,hV,bound⟩ := graphPolynomial hF r U e
  refine ⟨N,V,v,hV,?_⟩
  intro G
  obtain ⟨ht,yes,no⟩ := test _ _ _ _ _ (hb G) (claim G)
  exact ⟨ht.mono (bound G),yes,no⟩

-- uses: prepareTrial satPlan randomTrial
theorem randomSAT (hd : 1 ≤ d) (hb : 1 ≤ B) (hf : Adequate d f) (fit : Fits d B good)
    (alg : Trials d good) : RandomSATTime (fun n => (2:ℝ)^f n) := by
  obtain ⟨P,K,M,check,hc,run⟩ := alg
  obtain ⟨t,H,prep,small,len,valid⟩ := satPlan hd hb hf fit K
  obtain ⟨w,u,⟨A,time,ht,ha⟩,claim⟩ :=
    prepareTrial prep small valid Trial.satSource_yes run
  obtain ⟨N,U,e,test⟩ := randomTrial A M (check := check) hc
  obtain ⟨C,r,bound⟩ := (len.add ht).poly
    (fun q => add_nonneg (Nat.cast_nonneg _) (ha q).pos.le) U e
  refine ⟨N,C,r,?_⟩
  intro q
  obtain ⟨halt,yes,no⟩ := test _ _ _ _ _ (ha q) (claim q)
  exact ⟨halt.mono (bound q),yes,no⟩

end SantaClaus.MinGroup
