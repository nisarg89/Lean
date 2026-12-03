import EF1FPO.StronglyPolynomial.ForestPlacement
import EF1FPO.StronglyPolynomial.StrictEndpointService
import EF1FPO.StronglyPolynomial.ForestStrictSite
import EF1FPO.StronglyPolynomial.AmbientEndpointPass

/-! Actual forest and prepared-input receipts for every native endpoint call. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ForestStrictAnchor
open OAI.Optimization.LinearProgramming RAM
open V5Eliminate (Invariant Mask working)
open ForestPlacement (Ready held protectedData)
open V5NativeSearchSetup (Mem)
open V5CeilingPassRAM (staysIndex)
open NativePrimitiveNames (strictCount)

noncomputable def d (J : Instance) : V5DecisionAlgorithm.Input J :=
  ⟨(V5ForestBuild.factors J).rho,(V5ForestBuild.factors J).phi⟩

theorem input_matches (J : Instance) : (d J).Matches (V5CeilingStep.asLocalize (V5ForestBuild.factors J)) := ⟨fun _ => rfl,rfl⟩

theorem reach {I : Instance} (P : Preparation I true) (prepared : P.IsPreparation)
    (mask : Mask P.prepared) (w : I.Weights) (inv : Invariant P mask w) (orig booted m u t : Mem)
    (C e cap : ℕ) (boot : V5NativeProducer.BootAt P orig booted) (h : Ready booted m)
    (publicN : booted.index 41=I.n) (publicM : booted.index 42=I.m)
    (input : V5ImbalanceRAM.Input (V5ForestBuild.factors (working P.prepared mask)) m)
    (phi : m.data 6=(V5ForestBuild.factors (working P.prepared mask)).phi) (zero : m.data 7=0)
    (backup : EndpointPass.BackupAt P.prepared.n m u)
    (setup : V5ParametricBudgetRAM.Ready EndpointPass.Ambient.budgetPorts C e I.n I.m u t)
    (lo : 1024≤cap) (span : RuntimeWorkspace.limitCap (strictCount (working P.prepared mask)) P.prepared.n≤cap)
    (room : cap<booted.index 44) :
    ForestStrictSite.At (working P.prepared mask) (d (working P.prepared mask)) I.n I.m cap t ∧
      (∀ j∈protectedData booted, cap<j ∧ j<t.index 45) ∧
      t.index 46=booted.index 46 := by
  let J := working P.prepared mask
  let f := V5ForestBuild.factors J
  have move (j : ℕ) (lo : j<512) (diff : j≠502) (ptr : j≠484) (cur : j≠488) :
      t.index j=m.index j :=
    (setup.lowFrame ⟨j,lo⟩ (fun eq => diff (congrArg Fin.val eq))).trans (backup.frame _ ptr cur)
  have keep (j : ℕ) (lo : j<512) (diff : j≠502) (ptr : j≠484) (cur : j≠488)
      (heldAt : staysIndex held j) (ne : j≠24) : t.index j=booted.index j :=
    (move j lo diff ptr cur).trans (h j heldAt ne)
  have t41 := keep 41 (by decide) (by decide) (by decide) (by decide)
    (by simp [staysIndex,held]) (by decide)
  have t42 := keep 42 (by decide) (by decide) (by decide) (by decide)
    (by simp [staysIndex,held]) (by decide)
  have t46 := keep 46 (by decide) (by decide) (by decide) (by decide)
    (by simp [staysIndex,held]) (by decide)
  have mem46 := move 46 (by decide) (by decide) (by decide) (by decide)
  have t45 := keep 45 (by decide) (by decide) (by decide) (by decide)
    (by simp [staysIndex,held]) (by decide)
  have t11 := keep 11 (by decide) (by decide) (by decide) (by decide)
    (by simp [staysIndex]) (by decide)
  have t13 := keep 13 (by decide) (by decide) (by decide) (by decide)
    (by simp [staysIndex]) (by decide)
  have map : t.index 484=t.index 46+J.n := by
    rw [setup.lowFrame ⟨484,by decide⟩ (by decide),mem46]
    exact backup.place
  have da : t.data=m.data := setup.data.trans backup.data
  obtain ⟨rhoEnd,rootEq,valEnd,band⟩ := ForestPlacement.ready_ranges P boot h
  have shapes (i : J.Agent) : J.PositiveRow i := by
    obtain ⟨g,gv,_⟩ := V5CeilingStep.privateGoods P prepared inv i
    refine ⟨g,?_⟩
    change (0 : ℝ)<(J.v i g : ℝ)
    rw [gv]
    norm_num
  have capVal : cap<t.index 11 := by
    rw [t11]
    have bt := boot.placement.keysBeforeImmutable
    have bi := boot.placement.immutableBeforeWorking
    omega
  have capRho : cap<t.index 13 := by
    have bound : cap<orig.index 11 := (t11.trans boot.mask) ▸ capVal
    rw [t13,boot.factors,boot.flags]
    omega
  have forestRanges : t.index 11+J.n*J.m ≤ t.index 45 ∧ t.index 13+J.n ≤ t.index 45 ∧
      t.index 45+J.n=t.index 46 := by
    rw [move 11 (by decide) (by decide) (by decide) (by decide),
      move 13 (by decide) (by decide) (by decide) (by decide),
      move 45 (by decide) (by decide) (by decide) (by decide),mem46]
    exact ⟨valEnd,rhoEnd,rootEq.symm⟩
  refine ⟨⟨t41.trans publicN,t42.trans publicM,
    (move 8 (by decide) (by decide) (by decide) (by decide)).trans input.rows,
    (move 6 (by decide) (by decide) (by decide) (by decide)).trans input.cols,
    StrictEndpointService.working_shape P prepared mask,lo,span,capVal,capRho,forestRanges,map,
    ?_,?_,(congrFun da 6).trans phi,(congrFun da 7).trans zero⟩,?_,t46⟩
  · intro i g
    rw [da,move 11 (by decide) (by decide) (by decide) (by decide)]
    exact input.vals i g
  · intro i
    obtain ⟨g,hg⟩ := shapes i
    rw [da,move 13 (by decide) (by decide) (by decide) (by decide)]
    exact input.rho i g (by exact_mod_cast hg)
  · intro j hj
    have low : booted.index 44 ≤ j := hj.1
    rw [move 45 (by decide) (by decide) (by decide) (by decide)]
    exact ⟨room.trans_le low,(band j hj).2⟩

end EF1FPO.StronglyPolynomial.ForestStrictAnchor
