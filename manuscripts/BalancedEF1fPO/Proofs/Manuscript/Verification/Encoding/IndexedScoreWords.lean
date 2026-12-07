import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleProgramRows
import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.IndexedPriceCoordinates
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput
import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedMiddleWord
import ArithmeticPrograms.Rational.RationalWordOrderFP

/-! Direct comparisons of signed supported-face scores and strict positive price weights. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedScoreWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open BoundedLaxFieldsFP ComparisonGridIndex IndexedMiddleWord Lax109476.RationalEncoding
abbrev W := List Bool
def raw (z : W) := pairFst z
def vec (z : W) := pairSnd z
noncomputable def agents (z : W) := get 0 (raw z)
noncomputable def items (z : W) := get 1 (raw z)
def idx (z : W) := (pairSnd z).length
noncomputable def score (ctx : W→W) (i g : W→ℕ) (z : W) :=
  run .sub (run .mul (IndexedPriceCoordinates.beta (fun z=>vec (ctx z)) i z) (ComparisonRawInput.entry (fun z=>raw (ctx z)) i g z))
    (IndexedPriceCoordinates.zeta (fun z=>vec (ctx z)) (fun z=>agents (ctx z)) i z)
def state {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (x : ComparisonMarginColumn (p+1) 0→ℚ) :=
  pair (ComparisonRawInput.raw (instanceOf a)) (block (encodeVector (x ∘ column p)))
noncomputable def positive (z : W) := ∀ i<agents z, RationalWordOrderFP.positive
  (IndexedPriceCoordinates.beta (fun u=>vec (pairFst u)) idx (child z i))
noncomputable def slot (z : W) := idx z/items (pairFst z)
noncomputable def item (z : W) := idx z%items (pairFst z)
noncomputable def compareRow (z : W) := RationalWordOrderFP.le
  (score (fun u=>pairFst (pairFst u)) idx (fun u=>item (pairFst u)) z)
  (score (fun u=>pairFst (pairFst u)) (fun u=>slot (pairFst u)) (fun u=>item (pairFst u)) z)
noncomputable def best (z : W) := ∀l<agents (pairFst z), compareRow (child z l)
theorem score_fp {ctx : W→W} {i g : W→ℕ} (hq : ctx∈FP) (hi : UnaryFn i) (hg : UnaryFn g) : score ctx i g∈FP := by
  have hv := mem_FP_comp hq Cobham.sndBlock_mem_FP
  have hr := mem_FP_comp hq Cobham.fstBlock_mem_FP
  have pp := IndexedPriceCoordinates.fp hv ((get_unary 0).comp hr) hi
  exact run_mem_FP .sub (run_mem_FP .mul pp.1 (ComparisonRawInput.entry_fp hr hi hg)) pp.2
theorem score_exact {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m)
    (x : ComparisonMarginColumn (p+1) 0→ℚ) (ctx : W→W) (i g : W→ℕ) (z : W) (h : ctx z=state a x)
    (l : Fin (p+1)) (v : Fin a.m) (hi : i z=l.val) (hg : g z=v.val) :
    score ctx i g z=rat (x (.inl (.inl l))*a.values l v-comparisonPotential 0 (comparisonMarginPoint x) l) := by
  let I := instanceOf a
  have hs : raw (ctx z)=ComparisonRawInput.raw I := by simp [h,state,raw,I]
  have hv : vec (ctx z)=block (encodeVector (x ∘ column p)) := by simp [h,state,vec]
  have hn : agents (ctx z)=p+1 := by
    rw [agents,hs]; exact (ComparisonRawInput.dims I hm).1
  have co := IndexedPriceCoordinates.read_exact x (fun z=>vec (ctx z)) (fun z=>agents (ctx z)) i z hv hn l hi
  have v' := ComparisonRawInput.entry_exact I hm (fun z=>raw (ctx z)) i g z hs
  unfold score
  simp only [co.1,co.2,v',hi,hg,run_rat,Op.eval]
  simp [ComparisonRawInput.extend,I,instanceOf,l.isLt,v.isLt]
theorem checks : FPPred positive ∧ FPPred best := by
  classical
  have ha : UnaryFn agents := (get_unary 0).comp Cobham.fstBlock_mem_FP
  have hm : UnaryFn items := (get_unary 1).comp Cobham.fstBlock_mem_FP
  have f := Cobham.fstBlock_mem_FP
  have f2 := mem_FP_comp f f
  have ix : UnaryFn idx := UnaryFn.index
  have hb := (IndexedPriceCoordinates.fp (mem_FP_comp f Cobham.sndBlock_mem_FP) (ha.comp f) ix).1
  have si : UnaryFn slot := ix.div (hm.comp f)
  have sg : UnaryFn item := ix.mod (hm.comp f)
  have a := score_fp f2 ix (sg.comp f)
  have b := score_fp f2 (si.comp f) (sg.comp f)
  exact ⟨FPPred.forall_lt ha (RationalWordOrderFP.positive_pred.comp hb),
    FPPred.forall_lt (ha.comp f) (RationalWordOrderFP.le_pred a b)⟩
theorem positive_exact {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) (x : ComparisonMarginColumn (p+1) 0→ℚ) :
    positive (state a x) ↔ ∀ i : Fin (p+1),0<x (.inl (.inl i)) := by
  let q := state a x
  have hn : agents q=p+1 := by simpa [q,state,agents,raw,instanceOf] using (ComparisonRawInput.dims (instanceOf a) hm).1
  have coord (i : Fin (p+1)) : IndexedPriceCoordinates.beta (fun u=>vec (pairFst u)) idx (child q i)=rat (x (.inl (.inl i))) := by
    exact (IndexedPriceCoordinates.read_exact x _ (fun _=>p+1) _ _ (by simp [q,vec,state,child]) rfl i (by simp [idx,child])).1
  change (∀i<agents q,_) ↔ _
  rw [hn]
  constructor
  · intro hh i
    exact (RationalWordOrderFP.positive_exact _).1 (coord i ▸ hh i i.isLt)
  · intro hh i hi
    rw [coord ⟨i,hi⟩]
    exact (RationalWordOrderFP.positive_exact _).2 (hh ⟨i,hi⟩)
theorem best_exact {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) (x : ComparisonMarginColumn (p+1) 0→ℚ)
    (i : Fin (p+1)) (g : Fin a.m) : best (child (state a x) (finProdFinEquiv (i,g)).val) ↔
      IsRationalMaximizer a.values (fun t=>x (.inl (.inl t))) (comparisonPotential 0 (comparisonMarginPoint x)) i g := by
  let q := state a x
  let key := finProdFinEquiv (i,g)
  let z := child q key
  have hn : agents (pairFst z)=p+1 := by simpa [z,q,child,state,agents,raw,instanceOf] using (ComparisonRawInput.dims (instanceOf a) hm).1
  have hm' : items (pairFst z)=a.m := by simpa [z,q,child,state,items,raw,instanceOf] using (ComparisonRawInput.dims (instanceOf a) hm).2
  have ik : idx z=g.val+a.m*i.val := by simp [z,key,idx,child]
  have hi : slot z=i.val := by
    rw [slot,hm',ik,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt g.isLt,Nat.zero_add]
  have hg : item z=g.val := by rw [item,hm',ik,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]
  have eq (t : Fin (p+1)) : compareRow (child z t) ↔
      x (.inl (.inl t))*a.values t g-comparisonPotential 0 (comparisonMarginPoint x) t ≤
      x (.inl (.inl i))*a.values i g-comparisonPotential 0 (comparisonMarginPoint x) i := by
    have a1 := score_exact a hm x (fun u=>pairFst (pairFst u)) idx (fun u=>item (pairFst u)) (child z t)
      (by simp [child,z,q]) t g (by simp [idx,child]) (by simpa [child] using hg)
    have a2 := score_exact a hm x (fun u=>pairFst (pairFst u)) (fun u=>slot (pairFst u)) (fun u=>item (pairFst u)) (child z t)
      (by simp [child,z,q]) i g (by simpa [child] using hi) (by simpa [child] using hg)
    simp only [compareRow,a1,a2,RationalWordOrderFP.le_exact]
  change (∀t<agents (pairFst z),_) ↔ _
  rw [hn]
  exact ⟨fun h t=>(eq t).1 (h t t.isLt),fun h t ht=>(eq ⟨t,ht⟩).2 (h ⟨t,ht⟩)⟩
end FairDivision.FE.MixedManna.IndexedScoreWords
