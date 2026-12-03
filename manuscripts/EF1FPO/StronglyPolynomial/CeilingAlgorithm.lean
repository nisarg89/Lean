import EF1FPO.StronglyPolynomial.ForestEndpointAssembly
import EF1FPO.StronglyPolynomial.ForestWidths
import EF1FPO.StronglyPolynomial.ForestArena
import EF1FPO.StronglyPolynomial.GridForestJoin
import EF1FPO.StronglyPolynomial.PassAssembly

/-! Compose the strict spending tests and the powered grid solver into the
pass that supplies the native ceiling-weight algorithm. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace EF1FPO.StronglyPolynomial.CeilingAlgorithm

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open RuntimeWorkspace (dimension limitCap factorBase)
open NativePrimitiveNames (strictCount)
open V5RamSize (Height)
open V5Preparation (Table)
open V5NativeProducer (Mem)

def StrictUniform (arenaC arenaE : ℕ) : Prop :=
  ∃ (C e : ℕ) (T Wd B H : Polynomial ℕ), (StrictCall.fragment C e).FixedAccess ∧
    (∀ x n m : ℕ, n+m ≤ 2*(x+1) →
      TrialBudget.Bound (dimension false n m) n (B.eval x)
        ExactController.coefficient ExactController.degree) ∧
    (∀ x m vBits u v : ℕ, m≤x → u≤vBits → v≤vBits →
      u+(v*(m+1)+m) ≤ H.eval (x+vBits+1)) ∧
    ∀ (J : Instance) (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J)
      (i : J.Agent) (N M X vBits W cap : ℕ) (q : ℚ) (slot : Option ℕ) (s : Mem),
    ∀ (matched : d.Matches f), StrictCall.Reachable J d i N M cap s → N+M ≤ X →
    max cap (factorBase (s.index 46) J.n) ≤ RAM.polyBound arenaC arenaE X →
    (∀ j g, ratBits (J.v j g) ≤ vBits) → (∀ j, ratBits (d.rho j) ≤ vBits) → ratBits d.phi ≤ vBits →
    512 ≤ cap → 0<q → Height (2*H.eval (X+vBits+1)+2) q →
    s.data StrictCall.bracket.query=q → V5ParametricBracketRAM.Slot StrictCall.bracket s slot →
    Wd.eval (X+vBits+1) ≤ W → V5ParametricBracketRAM.Safe W s →
    ∃ t v h, (StrictCall.fragment C e).Run (fun z => ratBits z ≤ W) s (T.eval X) t ∧
      StrictCall.Result matched i q slot (B.eval X) (H.eval (X+vBits+1)) cap s t v h

def GridUniform (arenaC arenaE : ℕ) : Prop :=
  ∃ (p : BitProgram) (A d C e : ℕ) (_ : (PoweredGridService.fragment p A d C e).FixedAccess)
    (P Q : Polynomial ℕ),
    ∀ (J : Instance) (b : J.Agent → ℚ) (phi : ℚ) (N M X L W : ℕ) (s : Mem),
      PoweredGridService.Entry J b phi N M s → N+M ≤ X → J.n+J.m ≤ X →
      (∀ i, 0 < b i) → 1 < phi → (∀ i, J.PositiveRow i) →
      let cap := limitCap (dimension true J.n J.m) J.n
      cap < s.index 11 → cap < s.index 13 →
      max cap (factorBase (s.index 46) J.n) ≤ RAM.polyBound arenaC arenaE X →
      (∀ i g, ratBits (J.v i g) ≤ L) → (∀ i, ratBits (b i) ≤ L) → ratBits phi ≤ L →
      Q.eval (X+L+1) ≤ W → V5NativeSearchSetup.Safe W s →
      ∃ (t : Mem) (w : J.Agent → ℚ),
        (PoweredGridService.fragment p A d C e).Run (fun q => ratBits q ≤ W) s (P.eval X) t ∧
        IsGreatest {x | V5Grid.PoweredPostfixed J b phi x} (fun i => (w i : ℝ)) ∧
        V5PoweredBidsRAM.Input J phi w t ∧ V5PoweredBidsRAM.Arithmetic (fun q => ratBits q ≤ W) J phi w ∧
        (∀ i, V5CeilingPassRAM.staysIndex ForestPlacement.held i → t.index i=s.index i) ∧
        (∀ j, cap < j → j < s.index 46 → t.data j=s.data j)

open V5Eliminate (working Invariant Mask)
open ForestPlacement (Ready held protectedData)
open V5CeilingPassRAM (staysIndex center)

private theorem cap_floor (D n : ℕ) : 1024 ≤ limitCap D n := by
  unfold limitCap V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout
    V5NativeSearchSetup.matrixOrigin
  dsimp
  omega

private theorem forest_room {J : Instance} {L D W : ℕ}
    (dims : J.n+J.m+L+1≤D) (wide : 4*ForestWidths.height D+7≤W) :
    3+2*(2*V5ForestDriverRAM.heightBudget J 0 L+L) ≤ W := by
  have positive : 0 < D := by omega
  have a : J.n≤D := by omega
  have b : J.n+J.m≤D := by omega
  have c : J.m≤D := by omega
  have l : L≤D := by omega
  have small : D≤D^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right positive (show 1 ≤ 5 by decide)
  have factors : V5ForestDriverRAM.heightBudget J 0 L ≤ D^5 := by
    unfold V5ForestDriverRAM.heightBudget
    rw [Nat.zero_add]
    calc
      _ ≤ D*(D*(D*(D*D))) := Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul a (Nat.mul_le_mul c l)))
      _ = _ := by ring
  unfold ForestWidths.height at wide
  omega

private theorem operand_width {J : Instance} {D L : ℕ} (h : ForestWidths.Bounds J D)
    (room : 4*ForestWidths.height D+7≤L) :
    D^5≤L ∧ D≤L ∧ (∀ i g, ratBits (J.v i g)≤L) ∧
      (∀ i, ratBits ((V5ForestBuild.factors J).rho i)≤L) ∧
      ratBits (V5ForestBuild.factors J).phi≤L ∧
      ∀ i, ratBits (center SemanticWitness.endpoints J i)≤L := by
  have positive : 0<D := Nat.zero_lt_of_lt h.dimensions
  have small : D≤D^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right positive (show 1≤5 by decide)
  refine ⟨?_,?_,fun i g => (h.values i g).ratBits.trans ?_,fun i => (h.rho i).ratBits.trans ?_,
    h.phi.ratBits.trans ?_,fun i => (h.center i).ratBits.trans ?_⟩ <;>
    unfold ForestWidths.height at * <;> omega

private noncomputable def passClock (C e : ℕ) (G : Polynomial ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  70*(x+1)^4+34*(x+1)^2+64*(x+1)^3+20*(x+1)^2+9+
    EndpointPass.Ambient.time C e+G

private theorem pass_clock {J : Instance} {x X : ℕ} (C e : ℕ) (G : Polynomial ℕ)
    (ambient : x≤X) (dims : J.n+J.m≤X) :
    V5CeilingPassRAM.cost J ((EndpointPass.Ambient.time C e).eval x)
      (G.eval X+(V5PoweredBidsRAM.cost J+4)) ≤ (passClock C e G).eval X := by
  have forest := (V5ForestDriverRAM.driver_polyCost J.n J.m).trans (V5RamSize.polyBound_mono_input dims)
  have imbalance := (V5ImbalanceRAM.scan_polyCost J.n J.m).trans (V5RamSize.polyBound_mono_input dims)
  have bids := (V5PoweredBidsRAM.cost_bound J).trans (V5RamSize.polyBound_mono_input dims)
  have endpoint : (EndpointPass.Ambient.time C e).eval x≤(EndpointPass.Ambient.time C e).eval X :=
    (TrialBudget.monotone (EndpointPass.Ambient.time C e)) ambient
  have pairs : J.n*J.m≤(X+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have delete : V5DeleteScanRAM.cost J ≤ 20*(X+1)^2 := by
    have positive : 1≤(X+1)^2 := Nat.one_le_pow _ _ (by omega)
    have steps := Nat.mul_le_mul_right 17 pairs
    simp only [V5DeleteScanRAM.cost, Nat.mul_comm _ 17] at *
    omega
  simp only [passClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]
  simp only [RAM.polyBound] at forest imbalance bids
  unfold V5CeilingPassRAM.cost
  omega

theorem exists_pass (strict : ∀ C e, StrictUniform C e) (grid : ∀ C e, GridUniform C e) :
    ∃ (arenaC arenaE : ℕ) (pass : Fragment) (_ : pass.FixedAccess)
      (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
      (C E : ℕ) (Q : Polynomial ℕ),
      V5CeilingStep.EndpointSound endpoints ∧ V5CeilingStep.GridSound grid ∧
        V5NativeProducer.PassSupplierReserved arenaC arenaE pass endpoints grid C E Q := by
  obtain ⟨arenaC,arenaE,reserve⟩ := ForestArena.exists_reserve
  let boundC := arenaC+4096
  let boundE := max arenaE 2
  obtain ⟨strictC,strictE,T,sw,B,H,strictFixed,budget,rootSize,strictRun⟩ := strict boundC boundE
  obtain ⟨p,A,d,gridC,gridE,gridFixed,G,gw,gridRun⟩ := grid boundC boundE
  let ordinal := T + StrictEndpointService.depthPolynomial.comp B + Polynomial.C 37
  obtain ⟨co,ex,ordinalFit⟩ := EndpointPass.Ambient.polynomial_twice ordinal
  obtain ⟨C,E,clockFit⟩ := EndpointPass.Ambient.polynomial_twice (passClock co ex G)
  let argument := Polynomial.C 2*Polynomial.X+ForestWidths.width+Polynomial.C 3
  let Q := sw.comp argument+gw.comp argument+ForestWidths.width+
    (Polynomial.C 4*(H.comp argument)+Polynomial.C 7)
  let oracle := StrictEndpointService.Callback strictC strictE
  let pass := PassAssembly.fragment oracle co ex p A d gridC gridE
  have fixed : pass.FixedAccess := by
    letI : (PoweredGridService.fragment p A d gridC gridE).FixedAccess := gridFixed
    dsimp only [pass]
    unfold PassAssembly.fragment
    infer_instance
  refine ⟨arenaC,arenaE,pass,fixed,SemanticWitness.endpoints,SemanticWitness.grid,C,E,Q,
    SemanticWitness.endpoints_sound,SemanticWitness.grid_sound,?_⟩
  intro n m hn a b _hb W s t P hwide safe prep receipt boot initial
  let x := n+m
  let X := 2*(x+1)
  let input := V5ScalarEnvelope.inputSize a b
  let D := V5ScalarEnvelope.ceilingDim input
  let L := V5Preparation.preparedBits n m (V5ScalarEnvelope.inputBits a b)
  let bits := ForestWidths.width.eval input
  let Y := X+bits+1
  have xBound : x ≤ X := by
    change x ≤ 2*(x+1)
    omega
  have hinput : x+1 ≤ input := by
    change x+1 ≤ x+V5ScalarEnvelope.inputBits a b+1
    omega
  have yBound : Y ≤ argument.eval input := by
    simp only [argument, Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    dsimp only [Y,X,bits]
    omega
  change Q.eval input≤W at hwide
  simp only [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_C] at hwide
  have slow : sw.eval (argument.eval input)≤W := by omega
  have glow : gw.eval (argument.eval input)≤W := by omega
  have widthStrict : sw.eval Y≤W := ((TrialBudget.monotone sw) yBound).trans slow
  have widthGrid : gw.eval Y≤W := ((TrialBudget.monotone gw) yBound).trans glow
  have widthRoot : 4*H.eval Y+7≤W := by
    have mono : H.eval Y≤H.eval (argument.eval input) := (TrialBudget.monotone H) yBound
    omega
  have widthRaw : bits≤W := by
    dsimp only [bits]
    omega
  have widthRawEq : bits=4*ForestWidths.height D+7 := ForestWidths.eval_width input
  have ambientShape (mask : Mask P.prepared) : (working P.prepared mask).n+(working P.prepared mask).m≤X :=
    EndpointPass.Ambient.working_dimensions P prep mask
  have preparedShape : P.prepared.n+P.prepared.m≤X :=
    ambientShape (V5Eliminate.initial P.prepared)
  obtain ⟨height,_,dims⟩ := V5ScalarEnvelope.prepared_height P prep
  have Wforest : 3+2*(2*V5ForestDriverRAM.heightBudget P.prepared 0 L+L)≤W :=
    forest_room dims (widthRawEq ▸ widthRaw)
  have keep := V5Preparation.keptCount_le P prep
  have rootAddress := (V5NativeProducer.boot_address_bound P s t arenaC arenaE keep receipt boot).2.2.2
  have h44 : RAM.polyBound arenaC arenaE x<t.index 44 :=
    (boot.descriptors 44 (by simp)).symm ▸ receipt.2.1
  have publishedN : t.index 41=n := (boot.descriptors 41 (by simp)).trans receipt.1.1.1.1
  have publishedM : t.index 42=m := (boot.descriptors 42 (by simp)).trans receipt.1.1.1.2.1
  have capRoom (J : Instance) (shape : J.n+J.m≤X) (isGrid : Bool) :
      limitCap (dimension isGrid J.n J.m) J.n < t.index 44 :=
    (reserve n m J.n J.m shape isGrid).trans h44
  have bothAddresses (isGrid : Bool) (J : Instance) (shape : J.n+J.m≤X)
      (agents : J.n=P.prepared.n) :
      max (limitCap (dimension isGrid J.n J.m) J.n) (factorBase (t.index 46) J.n) ≤
        RAM.polyBound boundC boundE X := by
    have low := reserve n m J.n J.m shape isGrid
    have target := (V5NativeProducer.addressUpper_monomial arenaC arenaE n m).trans
      (V5RamSize.polyBound_mono_input (C:=boundC) (E:=boundE) xBound)
    apply max_le
    · exact low.le.trans ((show RAM.polyBound arenaC arenaE x≤V5NativeProducer.addressUpper arenaC arenaE n m by
        change RAM.polyBound arenaC arenaE x ≤ RAM.polyBound arenaC arenaE x+_
        exact Nat.le_add_right _ _).trans target)
    · exact (show factorBase (t.index 46) J.n≤V5NativeProducer.addressUpper arenaC arenaE n m by
        rw [agents]; exact rootAddress).trans target
  have evalOrd : T.eval X+StrictEndpointService.depthPolynomial.eval (B.eval X)+37≤
      V5ParametricBudgetRAM.D0 co ex n m := by
    simpa only [ordinal,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,X,
      V5ParametricBudgetRAM.D0,x] using ordinalFit x
  have endpoint := ForestEndpointPass.from_forest P prep s t W strictC strictE co ex boot publishedN publishedM (by
    intro mask w u inv _ready _safe
    dsimp only
    intro _packet
    let J := working P.prepared mask
    let f := V5ForestBuild.factors J
    let din := ForestEndpointPass.decisionInput J f
    let cap := limitCap (dimension false J.n J.m) J.n
    have shape : J.n+J.m≤X := ambientShape mask
    have dh : strictCount J=dimension false J.n J.m := by
      simp [strictCount,NativePrimitiveNames.gainCount,dimension,RuntimeWorkspace.levelCount]
    have fit : limitCap (strictCount J) J.n≤cap := by rw [dh]
    have low : 1024≤cap := cap_floor _ _
    have roots := ForestWidths.prepared P prep mask w inv
    obtain ⟨rhoFits,valFits,valuations,ratios,phiBits,_⟩ := operand_width roots widthRawEq.ge
    have goods : J.m≤X := (Nat.le_add_left _ _).trans shape
    have rootBound := rootSize X J.m bits (D^5) D goods rhoFits valFits
    have address := bothAddresses false J shape rfl
    have clock : T.eval X+37≤V5ParametricBudgetRAM.D0 co ex n m := by
      exact (show T.eval X+37≤T.eval X+StrictEndpointService.depthPolynomial.eval (B.eval X)+37 by omega).trans evalOrd
    have depth : StrictEndpointService.depthPolynomial.eval (B.eval X)≤V5ParametricBudgetRAM.D0 co ex n m :=
      (show _≤T.eval X+StrictEndpointService.depthPolynomial.eval (B.eval X)+37 by omega).trans evalOrd
    have horizonRoom : X≤2*(X+1) := by omega
    have exactBudget := budget X J.n J.m (shape.trans horizonRoom)
    have law : StrictEndpointService.Law (ForestEndpointPass.matched_input J f)
        n m cap (B.eval X) (H.eval Y) W strictC strictE (T.eval X) (t.index 46) := by
      constructor
      intro i q slot v positive known query mode safe reachable anchored
      exact strictRun J din (V5CeilingStep.asLocalize f) i n m X bits W cap q slot v
        (ForestEndpointPass.matched_input J f) reachable xBound
        (by rw [anchored]; exact address) valuations ratios phiBits (by omega) positive known
        query mode widthStrict safe
    refine ⟨⟨cap,B.eval X,H.eval Y,D^5,D,T.eval X,low,fit,capRoom J shape false,
      ?_,law,roots.rho,roots.values,rootBound,widthRoot,clock,depth⟩⟩
    change TrialBudget.Bound (strictCount J) J.n (B.eval X) ExactController.coefficient ExactController.degree
    rw [dh]
    exact exactBudget)
  have gridKernel : GridForestJoin.Kernel P t (G.eval X) W (PoweredGridService.fragment p A d gridC gridE) := by
    intro mask w u inv ready
    dsimp only
    intro entry phiLarge positive positiveRows safe
    let J := working P.prepared mask
    let cap := limitCap (dimension true J.n J.m) J.n
    let f := V5ForestBuild.factors J
    let c := center SemanticWitness.endpoints J
    have shape : J.n+J.m≤X := ambientShape mask
    have low : cap<t.index 44 := capRoom J shape true
    have a11 : u.index 11=t.index 11 := ready 11 (by simp [staysIndex]) (by decide)
    have a13 : u.index 13=t.index 13 := ready 13 (by simp [staysIndex]) (by decide)
    have a46 : u.index 46=t.index 46 := ready 46 (by simp [staysIndex,held]) (by decide)
    have val : cap<u.index 11 := by
      have k := boot.placement.keysBeforeImmutable
      have b := boot.placement.immutableBeforeWorking
      omega
    have rho : cap<u.index 13 := by
      have capMask := a11 ▸ val
      rw [a13,boot.factors,boot.flags,←boot.mask]
      omega
    have roots := ForestWidths.prepared P prep mask w inv
    obtain ⟨_,_,valuations,_,phiBits,centers⟩ := operand_width roots widthRawEq.ge
    exact gridRun J c f.phi n m X bits W u entry xBound shape positive phiLarge positiveRows
      val rho (by rw [a46]; exact bothAddresses true J shape rfl) valuations centers phiBits widthGrid safe
  have solved := GridForestJoin.solved P s t (G.eval X) W p A d gridC gridE prep boot publishedN publishedM
    (capRoom P.prepared preparedShape true) gridKernel
  have elapsed := (pass_clock (J:=P.prepared) co ex G xBound preparedShape).trans (clockFit x)
  refine ⟨protectedData t,held,fun _ => Ready t,by simp [held],by simp [held],?_⟩
  exact PassAssembly.aligned P s t L W co ex (G.eval X) (RAM.polyBound C E x)
    oracle p A d gridC gridE prep boot height Wforest endpoint solved elapsed

end EF1FPO.StronglyPolynomial.CeilingAlgorithm
