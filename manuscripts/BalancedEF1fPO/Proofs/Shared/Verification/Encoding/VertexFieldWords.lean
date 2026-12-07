import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexInputs
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.VertexAddresses
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowWordProgram

/-! Physical coefficients for the numbered signed-rank network on its original succinct data. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace FairDivision.FE.MixedManna.Interval.VertexFieldWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open VertexAddresses VertexInputs VertexProgram BoundedFlowWordProgram
abbrev W := List Bool
def nodeCount (z : W) := nodes (N z) (M z) (high z)
def arcCount (z : W) := edges (N z) (M z) (high z)
def itemArcs (z : W) := choices (N z) (M z) (high z)
def slotsAt (z : W) := slots (N z) (high z)
def fromArc (z : W) (e : ℕ) := sourceNode (N z) (M z) (high z) e
noncomputable def toArc (z : W) (e : ℕ) :=
  targetNode (N z) (M z) (high z) e (signIndex z (item (N z) (high z) e))
def flag (i j : ℕ) : W := if i=j then rat 1 else rat 0
noncomputable def inc (z : W) (u e : ℕ) : W :=
  if u<nodeCount z ∧ e<arcCount z then run .sub (flag u (fromArc z e)) (flag u (toArc z e)) else rat 0
def capWord (z : W) (e : ℕ) : W := if e<arcCount z then FoldedWordLinear.natRat (capAt (N z) (M z) (high z) (low z) e) else rat 0
noncomputable def supWord (z : W) (u : ℕ) : W :=
  if u < M z then rat 1 else if u < M z+slotsAt z then rat 0
  else if u < M z+slotsAt z+N z then run .sub (rat 0) (FoldedWordLinear.natRat (low z))
  else if u<nodeCount z then run .sub (FoldedWordLinear.natRat (N z*low z)) (FoldedWordLinear.natRat (M z)) else rat 0
noncomputable def priWord (z : W) (e : ℕ) : W :=
  let n:=N z
  let H:=high z
  let g:=item n H e
  let i:=agent n H e
  if e < itemArcs z then run .add (run .mul (weight z i) (val z i g))
    (run .mul (run .mul (bonus z) (FoldedWordLinear.natRat (H-rank n H e))) (absPrice z g)) else rat 0
def secWord (z : W) (e : ℕ) : W := if e<arcCount z then big ((high z+1)*e) else rat 0
noncomputable def fields : Fields := ⟨nodeCount,arcCount,inc,capWord,supWord,priWord,secWord⟩
private theorem sizes : UnaryFn itemArcs ∧ UnaryFn slotsAt ∧ UnaryFn nodeCount ∧ UnaryFn arcCount := by
  obtain ⟨n,m,h,_,_⟩ := VertexInputs.dimensions
  have s:=n.mul ((UnaryFn.const 2).mul h)
  have a:=m.mul (n.mul h)
  exact ⟨a,s,m.add (s.add (n.add (UnaryFn.const 1))),a.add (s.add n)⟩

private theorem indices {q : W→W} {e : W→ℕ} (hq : q∈FP) (he : UnaryFn e) :
    UnaryFn (fun z => item (N (q z)) (high (q z)) (e z)) ∧
    UnaryFn (fun z => agent (N (q z)) (high (q z)) (e z)) ∧
    UnaryFn (fun z => rank (N (q z)) (high (q z)) (e z)) ∧
    UnaryFn (fun z => fromArc (q z) (e z)) ∧ UnaryFn (fun z => toArc (q z) (e z)) := by
  obtain ⟨n,m,h,_,_⟩ := VertexInputs.dimensions
  let hn:=n.comp hq
  let hm:=m.comp hq
  let hh:=h.comp hq
  let hslot:= (UnaryFn.const 2).mul hh
  let hc:=hn.mul hh
  let g:=he.div hc
  let i:=(he.mod hc).div hh
  let j:=(he.mod hc).mod hh
  let sa:=sizes.1.comp hq
  let ss:=sizes.2.1.comp hq
  let si:=(reads hq i g).2.2.2.1
  refine ⟨g,i,j,UnaryFn.ite (FPPred.lt he sa) g (hm.add (he.sub sa)),?_⟩
  exact UnaryFn.ite (FPPred.lt he sa) (hm.add ((j.add (hh.mul si)).add (hslot.mul i)))
    (UnaryFn.ite (FPPred.lt he (sa.add ss)) (hm.add (ss.add ((he.sub sa).div hslot))) (hm.add (ss.add hn)))

private theorem flag_fp {u v : W→ℕ} (hu : UnaryFn u) (hv : UnaryFn v) : (fun z => flag (u z) (v z))∈FP :=
  (FPPred.eq hu hv).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)
theorem poly : BoundedFlowWordProgram.Polynomial fields := by
  obtain ⟨n,m,h,l,eta⟩:=VertexInputs.dimensions
  obtain ⟨A,S,N',E⟩:=sizes
  refine ⟨N',E,?_,?_,?_,?_,?_⟩
  · intro q u e hq hu he
    have d:=indices hq he
    have guard:=(FPPred.lt hu (N'.comp hq)).and (FPPred.lt he (E.comp hq))
    exact guard.ite_mem_FP (run_mem_FP .sub (flag_fp hu d.2.2.2.1) (flag_fp hu d.2.2.2.2)) (constFn_mem_FP _)
  · intro q e hq he
    have cu:=UnaryFn.ite (FPPred.lt he ((A.comp hq).add (S.comp hq))) (UnaryFn.const 1) ((h.comp hq).sub (l.comp hq))
    exact (FPPred.lt he (E.comp hq)).ite_mem_FP (FoldedWordLinear.nat_fp cu) (constFn_mem_FP _)
  · intro q u hq hu
    have m':=m.comp hq
    have s':=m'.add (S.comp hq)
    have n':=n.comp hq
    have l':=l.comp hq
    have zero:=constFn_mem_FP (rat 0)
    exact (FPPred.lt hu m').ite_mem_FP (constFn_mem_FP _) ((FPPred.lt hu s').ite_mem_FP zero
      ((FPPred.lt hu (s'.add n')).ite_mem_FP (run_mem_FP .sub zero (FoldedWordLinear.nat_fp l'))
        ((FPPred.lt hu (N'.comp hq)).ite_mem_FP (run_mem_FP .sub (FoldedWordLinear.nat_fp (n'.mul l')) (FoldedWordLinear.nat_fp m')) zero)))
  · intro q e hq he
    have d:=indices hq he
    have f:=reads hq d.2.1 d.1
    exact (FPPred.lt he (A.comp hq)).ite_mem_FP (run_mem_FP .add (run_mem_FP .mul f.1 f.2.1)
      (run_mem_FP .mul (run_mem_FP .mul (mem_FP_comp (g:=bonus) hq eta) (FoldedWordLinear.nat_fp ((h.comp hq).sub d.2.2.1))) f.2.2.2.2)) (constFn_mem_FP _)
  · intro q e hq he
    exact (FPPred.lt he (E.comp hq)).ite_mem_FP (big_fp (((h.comp hq).add (UnaryFn.const 1)).mul he)) (constFn_mem_FP _)
set_option maxHeartbeats 6000000 in
theorem spells {n m : ℕ} (L r : ℕ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ) (p : Fin m → ℚ) (eta : ℚ) :
    Spells fields (input L (r+1) v w p eta) (data L r v w p eta) := by
  let z:=input L (r+1) v w p eta
  let D:=data L r v w p eta
  obtain ⟨hn,hm,hh,hl,hbonus,hw,hv,hp,hs,habs⟩ := on_input L (r+1) v w p eta
  have ns : nodeCount z=nodes n m (r+1) := by simp only [nodeCount,z,hn,hm,hh]
  have es : arcCount z=edges n m (r+1) := by simp only [arcCount,z,hn,hm,hh]
  have sc : slotsAt z=slots n (r+1) := by simp only [slotsAt,z,hn,hh]
  have ia : itemArcs z=choices n m (r+1) := by simp only [itemArcs,z,hn,hm,hh]
  have fromN (e : Fin (edges n m (r+1))) : fromArc z e=(D.tail e).val := by
    obtain ⟨a,rfl⟩:=(ac n m (r+1)).surjective e
    simpa only [fromArc,z,hn,hm,hh,D,data,Equiv.symm_apply_apply] using source a
  have toN (e : Fin (edges n m (r+1))) : toArc z e=(D.head e).val := by
    obtain ⟨a,rfl⟩:=(ac n m (r+1)).surjective e
    simpa only [toArc,z,hn,hm,hh,D,data,Equiv.symm_apply_apply] using target p (signIndex z) hs a
  have capN (e : Fin (edges n m (r+1))) : capAt n m (r+1) L e=D.cap e := by
    obtain ⟨a,rfl⟩:=(ac n m (r+1)).surjective e
    simpa only [D,data,Equiv.symm_apply_apply] using capacity L a
  have supN (i : Fin (nodes n m (r+1))) : supplyAt n m (r+1) L i=D.supply i := by
    obtain ⟨u,rfl⟩:=(vc n m (r+1)).surjective i
    simpa only [D,data,Equiv.symm_apply_apply] using supply_field L u
  have capOK (e : Fin (edges n m (r+1))) : capWord z e=rat (D.cap e:ℚ) := by
    rw [capWord,es,if_pos e.isLt,FoldedWordLinear.nat_word]
    rw [show N z=n from hn,show M z=m from hm,show high z=(r+1) from hh,show low z=L from hl,capN]
  have ic (i : Fin (nodes n m (r+1))) (e : Fin (edges n m (r+1))) : inc z i e=rat (directedIncidenceRat D.tail D.head i e) := by
    rw [inc,ns,es,if_pos ⟨i.isLt,e.isLt⟩,fromN,toN]
    by_cases a:i=D.tail e <;> by_cases b:i=D.head e <;>
      simp_all only [flag,directedIncidenceRat,Fin.ext_iff,ite_true,ite_false,run_rat,Op.eval]
  have supOK (i : Fin (nodes n m (r+1))) : supWord z i=rat (D.supply i:ℚ) := by
    rw [←supN]
    simp only [supWord,z,hm,hn,hl,sc,ns,show slotsAt (input L (r+1) v w p eta)=slots n (r+1) from sc,
      show nodeCount (input L (r+1) v w p eta)=nodes n m (r+1) from ns,if_pos i.isLt,supplyAt,FoldedWordLinear.nat_word,run_rat,Op.eval]
    split_ifs <;> push_cast <;> simp
  have priOK (e : Fin (edges n m (r+1))) : priWord z e=rat (D.primary e) := by
    obtain ⟨a,rfl⟩:=(ac n m (r+1)).surjective e
    simp only [D,data,Equiv.symm_apply_apply]
    rcases a with ⟨g,s⟩|j|i
    · have a:=choice_fields g s
      simp only [priWord,ia,show N z=n from hn,show high z=(r+1) from hh,if_pos a.1,a.2.1,a.2.2.1,a.2.2.2,
        show weight z s.1=rat (w s.1) from hw s.1,show val z s.1 g=rat (v s.1 g) from hv s.1 g,
        show bonus z=rat eta from hbonus,show absPrice z g=rat |p g| from habs g,FoldedWordLinear.nat_word,run_rat,Op.eval,profit,RankedScore.arc]
    · have off : ¬(ac n m (r+1) (.inr (.inl j))).val < choices n m (r+1) := by
        change ¬choices n m (r+1)+(slotCode n (r+1) j).val<choices n m (r+1); omega
      simp only [priWord,ia,if_neg off,profit]
    · have off : ¬(ac n m (r+1) (.inr (.inr i))).val < choices n m (r+1) := by
        change ¬choices n m (r+1)+(slots n (r+1)+i.val)<choices n m (r+1); omega
      simp only [priWord,ia,if_neg off,profit]
  have secOK (e : Fin (edges n m (r+1))) : secWord z e=rat (D.secondary e) := by
    rw [secWord,es,if_pos e.isLt,show high z=(r+1) from hh,big_exact]
    simp [D,data,BoundedFlowRadix.tie,radix,pow_mul]
  change Spells fields z D
  refine ⟨ns,es,?_,?_,?_,?_,?_⟩
  · intro i j
    change inc z i j=_
    by_cases a:i<nodes n m (r+1) <;> by_cases b:j<edges n m (r+1)
    · simpa only [fill,dif_pos a,dif_pos b] using ic ⟨i,a⟩ ⟨j,b⟩
    all_goals simp [inc,ns,es,fill,a,b]
  · intro e
    change capWord z e=_
    by_cases b:e<edges n m (r+1)
    · simpa only [fill,dif_pos b] using capOK ⟨e,b⟩
    · simp [capWord,fill,es,b]
  · intro i
    change supWord z i=_
    by_cases a:i<nodes n m (r+1)
    · simpa only [fill,dif_pos a] using supOK ⟨i,a⟩
    · have b1 : ¬i < m := by unfold nodes at a; omega
      have b2 : ¬i < m+slots n (r+1) := by unfold nodes at a; unfold slots; omega
      have b3 : ¬i < m+slots n (r+1)+n := by unfold nodes at a; unfold slots; omega
      simp only [supWord,show M z=m from hm,show N z=n from hn,sc,ns,if_neg b1,if_neg b2,if_neg b3,if_neg a,fill,dif_neg a]
  · intro e
    change priWord z e=_
    by_cases b:e<edges n m (r+1)
    · simpa only [fill,dif_pos b] using priOK ⟨e,b⟩
    · have d : ¬e<choices n m (r+1) := by unfold edges at b; unfold choices; omega
      simp only [priWord,ia,if_neg d,fill,dif_neg b]
  · intro e
    change secWord z e=_
    by_cases b:e<edges n m (r+1)
    · simpa only [fill,dif_pos b] using secOK ⟨e,b⟩
    · simp [secWord,fill,es,b]
end FairDivision.FE.MixedManna.Interval.VertexFieldWords
