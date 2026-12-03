import EF1FPO.StronglyPolynomial.StrictCall
import EF1FPO.StronglyPolynomial.EndpointService
import EF1FPO.StronglyPolynomial.EndpointPass
import EF1FPO.StronglyPolynomial.SemanticWitness
import EF1FPO.StronglyPolynomial.NestedDialogue
import EF1FPO.StronglyPolynomial.StrictTheoryTotal

/-! Supply ordinary bracket restarts from the fixed strict decision program.
The proof-level dialogue fixes a single verdict and chronological root list
for every positive probe, independently of the capture slot and machine scratch. -/
set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.StrictEndpointService

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5ParametricBracket (Ordinary)
open V5Parametric (Tree)
open V5ParametricBracketRAM (Scratch Safe Slot Report OracleRun Preserved oracleData oracleIndex)
open V5RamSize (Height)
open V5StrictRecorder (Chronology ordinary)
open V5StrictRecorder.Dialogue
open NativePrimitiveNames (strictCount)
open V5NativeShortQuery (capM)
open V5EllipsoidNativeSearch (horizon)

abbrev Mem := Memory ℚ

def rawScratch (J : Instance) (anchor : Mem) (cap : ℕ) : Scratch :=
  StrictCall.scratch J anchor cap

def scratch (J : Instance) (anchor : Mem) (cap : ℕ) : Scratch :=
  StrictCallFrame.scratch (rawScratch J anchor cap) (anchor.index StrictCallFrame.backupPointer)

noncomputable abbrev Callback (C e : ℕ) : Fragment := StrictCallFrame.fragment (StrictCall.fragment C e)

instance callbackFixedAccess (C e : ℕ) : (Callback C e).FixedAccess := by
  letI : (StrictCall.fragment C e).FixedAccess := StrictCall.fixedAccess C e
  unfold Callback
  infer_instance

def Theory {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (B H : ℕ) : Prop :=
  ∀ (i : J.Agent) q, 0 < q → ∃ verdict hist,
    (∃ calls ≤ horizon (strictCount J) (capM J.n),
      Search.Run ExactController.program (StrictCall.world matched i) (probe q) B verdict 0 (1,0) calls hist) ∧
    (verdict=true ↔ V5Localize.Decision f i (q : ℝ)) ∧
    ∀ a yes, (a,yes) ∈ hist → 0 < a ∧ Height H a

theorem theory {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (B H A V : ℕ)
    (bounded : TrialBudget.Bound (strictCount J) J.n B ExactController.coefficient ExactController.degree)
    (rho : ∀ i, Height A (d.rho i)) (values : ∀ i g, Height V (J.v i g))
    (root : A+(V*(J.m+1)+J.m) ≤ H) : Theory matched B H := by
  intro i q hq
  have pos (e : Fin (strictCount J)) : 0 < StrictCall.factors d e :=
    V5DecisionAlgorithm.factors_pos d _
  obtain ⟨out,hist,run,valid,sz⟩ := StrictVisitTheory.complete matched (StrictCall.factors d) pos
    (StrictCall.accepts d i) B bounded q hq A V rho values
  refine ⟨StrictCall.accepts d i out.paths,hist,run,?_ ,?_⟩
  · exact StrictVisitTheory.square_readout d f matched i q out valid
  · intro a yes seen
    obtain ⟨positive,h⟩ := sz a yes seen
    exact ⟨positive,h.mono root⟩

structure Law {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (N M cap B H W C e clock rootBase : ℕ) : Prop where
  raw : ∀ (i : J.Agent) q slot u, 0 < q → Height (2*H+2) q →
    u.data StrictCall.bracket.query = q → Slot StrictCall.bracket u slot → Safe W u →
    StrictCall.Reachable J d i N M cap u → u.index 46=rootBase →
    ∃ t verdict hist, (StrictCall.fragment C e).Run (fun z => ratBits z ≤ W) u clock t ∧
      StrictCall.Result matched i q slot B H cap u t verdict hist

structure Site (J : Instance) (d : V5DecisionAlgorithm.Input J) (N M cap : ℕ) (anchor : Mem) : Prop where
  backup : ∀ (i : J.Agent) s, V5EndpointRAM.Frame EndpointPass.root (scratch J anchor cap) J.n anchor s →
    s.index EndpointPass.root.agent = i.val → s.index StrictCallFrame.backupPointer = anchor.index StrictCallFrame.backupPointer
  zero : ∀ (i : J.Agent) s, V5EndpointRAM.Frame EndpointPass.root (scratch J anchor cap) J.n anchor s →
    s.index EndpointPass.root.agent = i.val → s.data 7 = 0
  padding : ∀ (i : J.Agent) s, V5EndpointRAM.Frame EndpointPass.root (scratch J anchor cap) J.n anchor s →
    s.index EndpointPass.root.agent = i.val → StrictCallFrame.Placement (rawScratch J anchor cap) s
  reach : ∀ (i : J.Agent) s u, V5EndpointRAM.Frame EndpointPass.root (scratch J anchor cap) J.n anchor s →
    s.index EndpointPass.root.agent = i.val → StrictCallFrame.Saved s u →
    StrictCall.Reachable J d i N M cap u ∧ u.index 46=anchor.index 46

private theorem histories_agree {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (B : ℕ)
    (verdict verdict' : Bool) (calls calls' : ℕ) (hist hist' : List (ℚ × Bool))
    (left : Search.Run ExactController.program (StrictCall.world matched i) (probe q) B verdict 0 (1,0) calls hist)
    (right : Search.Run ExactController.program (StrictCall.world matched i) (probe q) B verdict' 0 (1,0) calls' hist') :
    hist=hist' ∧ verdict=verdict' := by
  let P := ExactController.program
  let world := StrictCall.world matched i
  have limited k s w : ((world k s).batches.roots w).length ≤ J.n*J.m :=
    Search.Strict.bats_length matched _ _ w
  obtain ⟨l,_,lr,lv⟩ := Search.follows P world (probe q) B (J.n*J.m) verdict limited 0 (1,0) calls hist left
  obtain ⟨r,_,rr,rv⟩ := Search.follows P world (probe q) B (J.n*J.m) verdict' limited 0 (1,0) calls' hist' right
  have en := Nested.add_fuel (Search.flow P world) (probe q) l r (.outer (.inl (0,1,0))) verdict lv
  have es := Nested.add_fuel (Search.flow P world) (probe q) r l (.outer (.inl (0,1,0))) verdict' rv
  rw [Nat.add_comm r l,en] at es
  exact ⟨lr.symm.trans ((congrArg V5StrictRecorder.Dialogue.Report.answers es).trans rr),
    Option.some.inj (lv.symm.trans ((congrArg V5StrictRecorder.Dialogue.Report.result es).trans rv))⟩

theorem service {J : Instance} (d : V5DecisionAlgorithm.Input J) (f : V5Forest.Factors J)
    (matched : d.Matches (V5CeilingStep.asLocalize f)) (priv : V5Localize.PrivateCap J J.cap)
    (N M cap B H W C e clock D : ℕ) (anchor : Mem)
    (actual : Law matched N M cap B H W C e clock (anchor.index 46))
    (pure : Theory matched B H) (site : Site J d N M cap anchor)
    (place : V5EndpointRAM.Placement EndpointPass.root (scratch J anchor cap) J.n anchor)
    (depth : ((J.n*J.m+2)*B+2)*horizon (strictCount J) (capM J.n)+1 ≤ D)
    (time : clock+37 ≤ D) :
    ∃ (answer : J.Agent → Ordinary) (tree : J.Agent → Tree),
      V5EndpointRAM.Service EndpointPass.root (scratch J anchor cap) J.n W H D D
        (Callback C e) anchor (fun i => (SemanticWitness.endpoints J f i : ℝ)) answer tree := by
  classical
  let S := scratch J anchor cap
  let R := rawScratch J anchor cap
  let roots (i : J.Agent) (q : ℚ) : List (ℚ × Bool) :=
    if h : 0 < q then (pure i q h).choose_spec.choose else []
  let result (i : J.Agent) (q : ℚ) : Bool :=
    if h : 0 < q then (pure i q h).choose else false
  have exactFor (i : J.Agent) (q : ℚ) (h : 0 < q) :
      (∃ calls ≤ horizon (strictCount J) (capM J.n),
        Search.Run ExactController.program (StrictCall.world matched i) (probe q) B (result i q)
          0 (1,0) calls (roots i q)) ∧
      (result i q=true ↔ V5Localize.Decision (V5CeilingStep.asLocalize f) i (q : ℝ)) ∧
      ∀ a yes, (a,yes) ∈ roots i q → 0 < a ∧ Height H a := by
    simpa only [roots,result,dite_eq_left h] using (pure i q h).choose_spec.choose_spec
  have history (i : J.Agent) : Chronology (roots i) (result i) D H :=
    Search.Strict.chronology_of_runs matched (StrictCall.factors d)
      (V5TightPathsRAM.Reader.roster J.n (strictCount J)) (StrictCall.accepts d i) ExactController.program B
      (horizon (strictCount J) (capM J.n)) D H (roots i) (result i) depth
      (fun q h => (exactFor i q h).1) (fun q h => (exactFor i q h).2.2)
  have endpoint (i : J.Agent) := SemanticWitness.endpoints_sound J f priv i
  have closed (i : J.Agent) (q : ℚ) (h : 0 < q) :
      result i q=true ↔ (q : ℝ) ≤ (SemanticWitness.endpoints J f i : ℝ) :=
    ((exactFor i q h).2.1.trans ((endpoint i).2 _ (Rat.cast_pos.mpr h)))
  have run (i : J.Agent) (entry : Mem) (outer : V5EndpointRAM.Frame EndpointPass.root S J.n anchor entry)
      (agent : entry.index EndpointPass.root.agent = i.val) :
      OracleRun EndpointPass.root.bracket S W H (ordinary (roots i) (result i)) (Callback C e) D entry := by
    intro q slot s hq size atQ atSlot safe within
    have also : V5EndpointRAM.Frame EndpointPass.root S J.n anchor s := by
      constructor
      · intro j hj
        exact (within.1 j (fun h => hj (.inl h))).trans (outer.1 j hj)
      · intro j hj
        exact (within.2 j (fun h => hj (.inl h))).trans (outer.2 j hj)
    have atI : s.index EndpointPass.root.agent = i.val :=
      (within.2 _ (place.bracketIndex _ (.inl rfl))).trans agent
    obtain ⟨t,cold,report,frame⟩ := StrictCallFrame.wrap_run (StrictCall.fragment C e) R W clock
      (ordinary (roots i) (result i) q slot) s safe (site.zero i s also atI) (site.padding i s also atI) (by
        intro u saved localSafe
        obtain ⟨reachable,tape⟩ := site.reach i s u also atI saved
        have query : u.data StrictCall.bracket.query=q := by
          apply Eq.trans _ atQ
          apply saved.frame.1
          have h := (site.padding i s also atI).backup
          change (485:ℕ) ≠ s.index StrictCallFrame.backupPointer
          omega
        have mode : Slot StrictCall.bracket u slot := by
          cases slot with
          | none =>
            exact (saved.frame.2 _ (by unfold StrictCallFrame.savedIndex; decide)).trans atSlot
          | some k =>
            exact ⟨(saved.frame.2 _ (by unfold StrictCallFrame.savedIndex; decide)).trans atSlot.1,(saved.frame.2 _ (by unfold StrictCallFrame.savedIndex; decide)).trans atSlot.2⟩
        obtain ⟨v,b,h,exec,receipt⟩ := actual.raw i q slot u hq size query mode localSafe reachable tape
        obtain ⟨c,_,real⟩ := receipt.theory
        obtain ⟨c',_,sourceRun⟩ := (exactFor i q hq).1
        have eq := histories_agree matched i q B b (result i q) c c' h (roots i q) real sourceRun
        have same : StrictCall.scratch J u cap = R := by simp [R,rawScratch,StrictCall.scratch,tape]
        have bracketEq : StrictCall.bracket = StrictCallFrame.bracket := rfl
        refine ⟨v,exec,?_,by simpa only [same,bracketEq] using receipt.frame⟩
        have ff : V5StrictRecorder.rootAt ((roots i q).map Prod.fst) slot =
            (ordinary (roots i) (result i) q slot).next := by
          cases slot <;> simp [V5StrictRecorder.rootAt,ordinary]
        have report := receipt.report
        rw [eq.1,eq.2,ff] at report
        exact report)
    have b := site.backup i s also atI
    have bracketEq : EndpointPass.root.bracket = StrictCallFrame.bracket := rfl
    exact ⟨t,cold.mono time,report,by simpa only [b,bracketEq,S,scratch,R] using frame⟩
  obtain ⟨trees,checked⟩ := V5EndpointRAM.service_of_chronology EndpointPass.root S J.n W H D D
    (Callback C e) anchor (fun i => (SemanticWitness.endpoints J f i : ℝ)) roots result history
    (fun i => Rat.cast_pos.mpr (endpoint i).1) closed run
  exact ⟨_,trees,checked⟩

theorem working_shape {I : Instance} {mode : Bool} (P : Preparation I mode) (hP : P.IsPreparation)
    (s : V5Eliminate.Mask P.prepared) :
    (V5Eliminate.working P.prepared s).n = I.n ∧ (V5Eliminate.working P.prepared s).m ≤ I.n+I.m := by
  have h : P.keptCount ≤ I.m := by simpa using Fintype.card_le_of_injective P.keptGood hP.1.injective
  change I.n=I.n ∧ P.keptCount+I.n≤I.n+I.m
  omega

noncomputable def depthPolynomial : Polynomial ℕ :=
  let x := Polynomial.X
  ((x*x+2)*x+2)*x+1

theorem depth_le (J : Instance) (B : ℕ)
    (bounded : TrialBudget.Bound (strictCount J) J.n B ExactController.coefficient ExactController.degree) :
    ((J.n*J.m+2)*B+2)*horizon (strictCount J) (capM J.n)+1 ≤ depthPolynomial.eval B := by
  have positive : 0 < J.n*J.n := Nat.mul_pos J.hn J.hn
  have goods : J.m ≤ B := by
    have h : J.m ≤ J.n*J.n*J.m := Nat.le_mul_of_pos_left _ positive
    exact h.trans ((Nat.le_add_left _ _).trans bounded.dim)
  simp only [depthPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one]
  have n := bounded.agents
  have rounds := bounded.count
  gcongr

theorem center_width (J : Instance) (f : V5Forest.Factors J) (priv : V5Localize.PrivateCap J J.cap)
    (A V H W : ℕ) (rho : ∀ i, Height A (f.rho i)) (values : ∀ i g, Height V (J.v i g))
    (root : A+(V*(J.m+1)+J.m) ≤ H) (wide : 4*H+7 ≤ W) (i : J.Agent) :
    ratBits (f.rho i*SemanticWitness.endpoints J f i) ≤ W := by
  have hT := SemanticWitness.endpoint_roots J f priv i
  obtain ⟨j,goods,_,bound⟩ := hT
  have sum := V5RamSize.height_sum_nonneg goods (J.v j) (fun g _ => ⟨J.nonneg j g,values j g⟩)
  have card : goods.card ≤ J.m := by simpa using Finset.card_le_univ (s:=goods)
  have hSum : Height (V*(J.m+1)+J.m) (V5CeilingSize.rowSum J j goods) :=
    sum.mono (by gcongr)
  have hRoot : Height H (SemanticWitness.endpoints J f i) := by
    rw [bound,V5CeilingSize.decisionRoot]
    exact (((rho j).mul hSum).inv).mono root
  have h := ((rho i).mul hRoot).ratBits
  exact h.trans (by omega)

theorem supply {I : Instance} {mode : Bool} (P : Preparation I mode) (s : V5Eliminate.Mask P.prepared)
    (Dset Aset : Set ℕ) (N M cap B H W C e clock D V F : ℕ) (anchor : Mem)
    (d : V5DecisionAlgorithm.Input (V5Eliminate.working P.prepared s))
    (matched : d.Matches (V5CeilingStep.asLocalize (V5ForestBuild.factors (V5Eliminate.working P.prepared s))))
    (priv : V5Localize.PrivateCap (V5Eliminate.working P.prepared s) (V5Eliminate.working P.prepared s).cap)
    (actual : Law matched N M cap B H W C e clock (anchor.index 46)) (pure : Theory matched B H)
    (site : Site (V5Eliminate.working P.prepared s) d N M cap anchor)
    (place : EndpointPass.Placement (V5Eliminate.working P.prepared s) (scratch (V5Eliminate.working P.prepared s) anchor cap) Dset Aset anchor)
    (depth : let J := V5Eliminate.working P.prepared s
      ((J.n*J.m+2)*B+2)*horizon (strictCount J) (capM J.n)+1 ≤ D)
    (time : clock+37 ≤ D) (wide : 4*H+7 ≤ W)
    (rho : let J := V5Eliminate.working P.prepared s
      ∀ i, Height F ((V5ForestBuild.factors J).rho i))
    (values : let J := V5Eliminate.working P.prepared s
      ∀ i g, Height V (J.v i g))
    (root : F+(V*((V5Eliminate.working P.prepared s).m+1)+(V5Eliminate.working P.prepared s).m) ≤ H) :
    Nonempty (EndpointPass.Supply P s anchor Dset Aset W D (Callback C e) SemanticWitness.endpoints) := by
  let J := V5Eliminate.working P.prepared s
  let f := V5ForestBuild.factors J
  obtain ⟨answer,tree,core⟩ := service d f matched priv N M cap B H W C e clock D anchor actual pure site
    place.bracket depth time
  refine ⟨⟨scratch J anchor cap,H,answer,tree,place,wide,core,?_⟩⟩
  exact center_width J f priv F V H W rho values root wide

end EF1FPO.StronglyPolynomial.StrictEndpointService
