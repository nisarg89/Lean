import EF1FPO.StronglyPolynomial.PoweredGridService
import EF1FPO.StronglyPolynomial.SemanticWitness

/-! Open the actual masked/held tape to the grid runner, then verify the powered
bid input. SemanticWitness identifies the program's exact greatest solution. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.GridForestJoin
open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeSearchSetup (Mem)
open V5Eliminate (Invariant Mask working Pair)
open ForestPlacement (Ready protectedData held)
open V5NativeProducer (readWeight)
open V5CeilingPassRAM (staysIndex center)

def Kernel {I : Instance} (P : Preparation I true) (anchor : Mem) (G W : ℕ) (grid : Fragment) : Prop :=
  ∀ (s : Mask P.prepared) w (m : Mem), Invariant P s w → Ready anchor m →
    let J := working P.prepared s
    let phi := (V5ForestBuild.factors J).phi
    let b := center SemanticWitness.endpoints J
    PoweredGridService.Entry J b phi I.n I.m m → 1<phi → (∀ i, 0<b i) →
    (∀ i, J.PositiveRow i) → m.AllData (fun q => ratBits q≤W) →
    ∃ (t : Mem) (y : J.Agent → ℚ), grid.Run (fun q => ratBits q≤W) m G t ∧
      IsGreatest {x | V5Grid.PoweredPostfixed J b phi x} (fun i => (y i : ℝ)) ∧
      V5PoweredBidsRAM.Input J phi y t ∧ V5PoweredBidsRAM.Arithmetic (fun q => ratBits q≤W) J phi y ∧
      (∀ i, staysIndex held i → t.index i=m.index i) ∧
      (∀ j, RuntimeWorkspace.limitCap (RuntimeWorkspace.dimension true J.n J.m) J.n<j →
        j < m.index 46 → t.data j=m.data j)

theorem solved {I : Instance} (P : Preparation I true) (s₀ anchor : Mem) (G W : ℕ)
    (p : BitProgram) (A d C e : ℕ) (prepared : P.IsPreparation)
    (boot : V5NativeProducer.BootAt P s₀ anchor) (publicN : anchor.index 41=I.n) (publicM : anchor.index 42=I.m)
    (room : RuntimeWorkspace.limitCap (RuntimeWorkspace.dimension true P.prepared.n P.prepared.m)
      P.prepared.n < anchor.index 44)
    (kernel : Kernel P anchor G W (PoweredGridService.fragment p A d C e)) :
    PoweredBidsFrame.Solved P (readWeight anchor) (protectedData anchor) held (Ready anchor)
      (fun q => ratBits q≤W) G SemanticWitness.endpoints SemanticWitness.grid
      (PoweredGridService.fragment p A d C e) := by
  constructor
  intro mask w m inv ready safe zero encoded stop
  dsimp only
  intro phiGt phiAt centers
  let J := working P.prepared mask
  let f := V5ForestBuild.factors J
  let phi := f.phi
  let b := center SemanticWitness.endpoints J
  let cap := RuntimeWorkspace.limitCap (RuntimeWorkspace.dimension true J.n J.m) J.n
  have ix41 : m.index 41=I.n := (ready 41 (by simp [staysIndex,held]) (by decide)).trans publicN
  have ix42 : m.index 42=I.m := (ready 42 (by simp [staysIndex,held]) (by decide)).trans publicM
  have shape (j : ℕ) (hj : staysIndex held j) (ne : j≠24) : m.index j=anchor.index j := ready j hj ne
  have ix45 := shape 45 (by simp [staysIndex,held]) (by decide)
  have ix46 := shape 46 (by simp [staysIndex,held]) (by decide)
  have ix11 := shape 11 (by simp [staysIndex]) (by decide)
  have row : m.index 8=J.n := (shape 8 (by simp [staysIndex]) (by decide)).trans boot.placement.rows
  have col : m.index 6=J.m := (shape 6 (by simp [staysIndex]) (by decide)).trans boot.placement.cols
  have cells : m.index 28=J.n*J.m := (shape 28 (by simp [staysIndex]) (by decide)).trans boot.placement.cells
  have kept : P.keptCount≤I.m := by
    simpa using Fintype.card_le_of_injective P.keptGood prepared.1.injective
  have dims : J.n=I.n ∧ J.m≤I.n+I.m := by
    change I.n=I.n ∧ P.keptCount+I.n≤I.n+I.m
    omega
  obtain ⟨rho,roots,vals,band⟩ := ForestPlacement.ready_ranges P boot ready
  have capBound : cap<anchor.index 44 := room
  have capVal : cap < m.index 11 := by
    have one := boot.placement.keysBeforeImmutable
    have two := boot.placement.immutableBeforeWorking
    omega
  have priv : V5Localize.PrivateCap J J.cap := by
    intro i
    obtain ⟨g, vg, others⟩ := V5CeilingStep.privateGoods P prepared inv i
    have hv : J.value i g = (1 : ℝ)/4 := by
      change (J.v i g : ℝ) = _
      rw [vg]
      norm_num
    exact ⟨g,by rw [hv]; norm_num,fun j hj => Rat.cast_eq_zero.mpr (others j hj),
      by rw [hv]; norm_num [Instance.cap]⟩
  have pos (i : J.Agent) : 0<b i :=
    mul_pos (f.rho_pos i) (SemanticWitness.endpoints_sound J f priv i).1
  have positiveRows (i : J.Agent) : J.PositiveRow i := (priv i).imp (fun _ hi => hi.1)
  have entry : PoweredGridService.Entry J b phi I.n I.m m :=
    ⟨ix41,ix42,dims,row,col,cells,stop,zero,phiAt,
      fun i => by simpa only [ix45,readWeight,b] using centers i,
      fun i g => encoded (i,g),
      ⟨vals,roots.ge,rho⟩⟩
  obtain ⟨t,y,run,optimal,staged,arithmetic,index,retain⟩ :=
    kernel mask w m inv ready entry phiGt pos positiveRows safe
  have eq : y=SemanticWitness.grid J b phi := by
    have canonical := SemanticWitness.grid_sound J b phi pos phiGt positiveRows
    have largest : (fun i => (y i : ℝ)) = fun i => (SemanticWitness.grid J b phi i : ℝ) :=
      le_antisymm (canonical.2 optimal.1) (optimal.2 canonical.1)
    funext i
    exact Rat.cast_injective (congrFun largest i)
  refine ⟨t,run,?_,eq ▸ staged,eq ▸ arithmetic,?_⟩
  · refine ⟨?_,index,?_,staged.zeroReg.trans zero.symm⟩
    · intro a
      have loc : a.1.val*J.m+a.2.val < J.n*J.m := V5GridGainsRAM.flatten_lt a.1.isLt a.2.isLt
      have base : m.index 11+J.n*J.m ≤ m.index 45 := vals
      have out : m.index 45+J.n=m.index 46 := roots.symm
      have source : V5MaskRAM.cell J t a=V5MaskRAM.cell J m a := by
        unfold V5MaskRAM.cell
        rw [index 11 (by simp [staysIndex])]
      rw [source]
      apply retain
      · change cap < m.index 11+a.1.val*J.m+a.2.val
        omega
      · change m.index 11+a.1.val*J.m+a.2.val < m.index 46
        omega
    · intro j hj
      have h : anchor.index 44 ≤ j ∧ j<anchor.index 11 := hj
      have high := (band j hj).2
      have len : m.index 45+J.n=m.index 46 := roots.symm
      exact retain j (capBound.trans_le h.1) (by omega)
  · constructor
    · intro j hj
      have h : j ∈ held ∧ j≠38 ∧ j≠41 := hj
      simp only [held,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      obtain ⟨a,b,c⟩ := h
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [V5PoweredDeleteRAM.keptIndex,V5PoweredBidsRAM.protectedIndex,V5DeleteScanRAM.protectedIndex] at *
    · intro j hj
      have h : anchor.index 44 ≤ j ∧ j<anchor.index 11 := hj
      have ht11 := index 11 (by simp [staysIndex])
      have refs := staged.valBeforeW
      have leads := staged.wBeforeBid
      have mid := staged.bidBeforeCol
      have last := staged.colBeforeMax
      exact ⟨(by decide : 3≤24).trans (band j hj).1,
        .inl (by omega),.inl (by omega),.inl (by omega)⟩

end EF1FPO.StronglyPolynomial.GridForestJoin
