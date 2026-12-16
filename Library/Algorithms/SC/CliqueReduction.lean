import Algorithms.SC.Classes

/-! Composition of a parameterized reduction with the defining reduction to Clique. -/
noncomputable section
namespace SantaClaus

theorem cliqueHard {Y : Type} {dst : Y → Word} {key : Y → ℕ} {accept reject : Y → Prop}
    (h : ParamReduction cliqueBits CliqueInput.k IsCliqueYes dst key accept reject) :
    WHard dst key accept reject := by
  obtain ⟨N,g,q,e,hg,hq,run⟩ := h
  intro X enc param yes source
  obtain ⟨M,f,l,d,hf,hl,read⟩ := source
  let bound := fun k => prefixMax g (l k)
  have hb : Computable bound := (computable_prefixMax hg).comp hl
  refine ⟨compose M N,fun k => 2*f k+1+bound k*(f k+1)^e,
    fun k => prefixMax q (l k),d+d*e,?_,(computable_prefixMax hq).comp hl,?_⟩
  · exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) hf) (Computable.const 1))
      (Primrec.nat_mul.to_comp.comp hb
        (computable_natPow (Primrec.nat_add.to_comp.comp hf (Computable.const 1)) e))
  intro x
  obtain ⟨G,hG,hk,hy,hn⟩ := read x
  obtain ⟨y,hr,hq,hyes,hno⟩ := run G
  refine ⟨y,?_,hq.trans (le_prefixMax q hk),hyes ∘ hy,hno ∘ hn⟩
  have hle : (g G.k : ℝ) ≤ bound (param x) := by exact_mod_cast le_prefixMax g hk
  have hr' := hr.mono (mul_le_mul_of_nonneg_right hle
    (by positivity : 0 ≤ ((cliqueBits G).length + 1 : ℝ)^e))
  exact (hG.comp hr').mono (composedTimeBound _ _ _ _ _ _ hG.length_le)

end SantaClaus
