import EF1FPO.StronglyPolynomial.ProducerPrepare
import EF1FPO.StronglyPolynomial.ProducerRoundNative
import EF1FPO.StronglyPolynomial.ProducerWeight
import EF1FPO.StronglyPolynomial.CeilingPassRAM
import OAI.Optimization.LinearProgramming.RAM.FrameHeaders
import OAI.Optimization.LinearProgramming.OracleSpec.PriceUniform

/-! Assembly of table preparation, ceiling-weight search and owner recovery.
The proof relates the output weights to the address layout computed at startup
for each invocation. -/

set_option autoImplicit false

namespace EF1FPO.V5NativeProducer

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape
open V5ProducerComposition

abbrev Mem := Memory ℚ
abbrev ports := V5ProducerPrepare.ports (fun _ => 0)

/-- Static descriptor values and separation omitted from the previous prepare result. -/
structure PreparedPlacement {I : Instance} (P : Preparation I true) (s : Mem) : Prop where
  rows : s.index 8 = P.prepared.n
  cols : s.index 6 = P.prepared.m
  cells : s.index 28 = P.prepared.n * P.prepared.m
  keysHigh : 41 ≤ s.index 44
  keysBeforeImmutable : s.index 44 + P.keptCount ≤ s.index 43
  immutableBeforeWorking : s.index 43 + P.prepared.n * P.prepared.m ≤ s.index 11

def representation : Representation := V5ProducerRoundNative.withReadableWeights
  { V5ProducerPrepare.representation (fun _ => 0) with
    prepared := fun P s => (V5ProducerPrepare.representation (fun _ => 0)).prepared P s ∧
      PreparedPlacement P s }

/-- The forest owns two fresh contiguous banks. The retained mask and static
    prepared data stay live, and the separate weight bank is the rounding ABI. -/
structure BootAt {I : Instance} (P : Preparation I true) (s t : Mem) : Prop where
  placement : PreparedPlacement P t
  mask : t.index 11 = s.index 11
  flags : t.index 12 = s.index 11 + P.prepared.n * P.prepared.m + 1024
  factors : t.index 13 = t.index 12 + (P.prepared.n + P.prepared.m)
  goodFlags : t.index 9 = t.index 12 + P.prepared.n
  goodFactors : t.index 10 = t.index 13 + P.prepared.n
  vertices : t.index 15 = P.prepared.n + P.prepared.m
  weights : t.index 45 = t.index 13 + (P.prepared.n + P.prepared.m)
  rootTape : t.index 46 = t.index 45 + P.prepared.n
  descriptors : ∀ j ∈ ([38, 41, 42, 43, 44] : List ℕ), t.index j = s.index j
  data : ∀ j, j ≠ 7 → t.data j = s.data j
  zero : t.data 7 = 0

def bootPlan : Call.HeaderPlan 47 :=
  [(15, .reg 8 + .reg 6), (12, .reg 11 + .reg 28 + 1024),
   (13, .reg 12 + .reg 15), (9, .reg 12 + .reg 8), (10, .reg 13 + .reg 8),
   (45, .reg 13 + .reg 15), (46, .reg 45 + .reg 8)]

def boot : Fragment := .ofBlock (.seq (Call.HeaderPlan.code 240 bootPlan) (.op (.const 7 0)))

instance : boot.FixedAccess := by
  unfold boot
  infer_instance

theorem prepare_sound : PrepareSound representation V5ProducerPrepare.concreteStage := by
  intro n m hn a b hb W s hW hs hin
  let weight : ℕ → ℕ := fun _ => 0
  obtain ⟨P, u, r, t, _, hpre, hP, hframe⟩ :=
    V5ProducerPrepare.run_prefix weight hn a b hb W s hW hs hin
  obtain ⟨v, htable, hrep, hrows, hcols, hcells, hkeys, hi, hw⟩ :=
    V5ProducerPrepare.tableRun_with_placement weight hb P hP u r t hW hpre.safe_end hframe
  have hall := (hpre.seq htable).mono (V5RamSize.polyBound_add_le 310 110 3 3 (n + m))
  exact ⟨v, P, hall, hP, hrep, hrows, hcols, hcells, hkeys, hi, hw⟩

theorem boot_correct {I : Instance} (P : Preparation I true) (hP : P.IsPreparation) (s : Mem)
    (W : ℕ) (hs : Safe W s) (hzero : 3 ≤ W) (h : PreparedPlacement P s) :
    ∃ t, boot.Run (fun q => RAM.ratBits q ≤ W) s (RAM.polyBound 5000 2 (I.n + I.m)) t ∧
      BootAt P s t := by
  let env : Fin 47 → ℕ := fun j => s.index j
  obtain ⟨u, k, run, hk, hdata, hindex⟩ := Call.HeaderPlan.correct (P := fun q : ℚ => RAM.ratBits q ≤ W)
    bootPlan 240 (by decide) s env (fun _ => rfl) hs
  let t := u.putData 7 0
  have hz : RAM.ratBits (0 : ℚ) ≤ W := (show RAM.ratBits (0 : ℚ) = 3 by decide).le.trans hzero
  have safe_u : Safe W u := run.safe_end
  have clear : Block.Eval (Safe W) (.op (.const 7 0)) u 1 t :=
    Block.Eval.op_const u 7 0 safe_u (safe_u.putData 7 hz)
  have he (j : Fin 47) : t.index j = Call.HeaderPlan.output bootPlan env j := hindex j
  have cols : t.index 6 = s.index 6 := by simpa [Call.HeaderPlan.output, bootPlan, env] using he 6
  have rows : t.index 8 = s.index 8 := by simpa [Call.HeaderPlan.output, bootPlan, env] using he 8
  have cells : t.index 28 = s.index 28 := by simpa [Call.HeaderPlan.output, bootPlan, env] using he 28
  have mask : t.index 11 = s.index 11 := by simpa [Call.HeaderPlan.output, bootPlan, env] using he 11
  have frame : ∀ j ∈ ([38, 41, 42, 43, 44] : List ℕ), t.index j = s.index j := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · simpa [Call.HeaderPlan.output, bootPlan, env] using he 38
    · simpa [Call.HeaderPlan.output, bootPlan, env] using he 41
    · simpa [Call.HeaderPlan.output, bootPlan, env] using he 42
    · simpa [Call.HeaderPlan.output, bootPlan, env] using he 43
    · simpa [Call.HeaderPlan.output, bootPlan, env] using he 44
  have h43 := frame 43 (by simp)
  have h44 := frame 44 (by simp)
  have placed : PreparedPlacement P t :=
    ⟨rows.trans h.rows, cols.trans h.cols, cells.trans h.cells, h44.symm ▸ h.keysHigh,
      h43.symm ▸ h44.symm ▸ h.keysBeforeImmutable,
      mask.symm ▸ h43.symm ▸ h.immutableBeforeWorking⟩
  have vertices : t.index 15 = P.prepared.n + P.prepared.m := by
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.rows, h.cols] using he 15
  have flags : t.index 12 = s.index 11 + P.prepared.n * P.prepared.m + 1024 := by
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.cells] using he 12
  have factors : t.index 13 = t.index 12 + (P.prepared.n + P.prepared.m) := by
    simp only [flags]
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.rows, h.cols, h.cells] using he 13
  have goodFlags : t.index 9 = t.index 12 + P.prepared.n := by
    simp only [flags]
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.rows, h.cells] using he 9
  have goodFactors : t.index 10 = t.index 13 + P.prepared.n := by
    simp only [factors, flags]
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.rows, h.cols, h.cells] using he 10
  have weights : t.index 45 = t.index 13 + (P.prepared.n + P.prepared.m) := by
    simp only [factors, flags]
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.rows, h.cols, h.cells] using he 45
  have rootTape : t.index 46 = t.index 45 + P.prepared.n := by
    simp only [weights, factors, flags]
    simpa [bootPlan, Call.HeaderPlan.output, env, AddressTerm.value, AddressOp.value, h.rows, h.cols, h.cells] using he 46
  refine ⟨t, (Fragment.Run.ofBlock (run.seq clear)).mono ?_,
    ⟨placed, mask, flags, factors, goodFlags, goodFactors, vertices, weights, rootTape, frame,
      fun j hj => (Memory.putData_ne u hj 0).trans (congrFun hdata j), by simp [t]⟩⟩
  let N := I.n + I.m + 1
  have hsN : 1 ≤ N := by dsimp [N]; omega
  have hnsq : N ≤ N ^ 2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left N hsN
  have hcap : P.prepared.m ≤ N := by
    change P.keptCount + I.n ≤ N
    have hkept : P.keptCount ≤ I.m := by
      simpa using Fintype.card_le_of_injective P.keptGood hP.1.injective
    dsimp [N]
    omega
  have hrow : P.prepared.n ≤ N := by change I.n ≤ N; dsimp [N]; omega
  have hprod : P.prepared.n * P.prepared.m ≤ N^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hrow hcap
  have clock : Call.HeaderPlan.cost bootPlan env + 1 ≤ 5000 * N^2 := by
    simp [Call.HeaderPlan.cost, bootPlan, env, AddressTerm.cost, AddressOp.cost,
      AddressTerm.value, AddressOp.value, h.rows, h.cols, h.cells]
    have hres := hcap.trans hnsq
    have hres' := hrow.trans hnsq
    have hconst := hsN.trans hnsq
    omega
  exact (Nat.add_le_add_right hk 1).trans clock

def readWeight (s : Mem) (i : ℕ) : ℕ := s.index 45 + i

private def PassSupplierWith (R : Representation) (pass : Fragment) (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (C E : ℕ) (Q : Polynomial ℕ) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g)
    (W : ℕ) (s t : Mem) (P : Preparation (V5Preparation.integral hn a b) true),
    Width Q a b ≤ W → Safe W t → P.IsPreparation → R.prepared P s → BootAt P s t →
    V5MaskRAM.Rep P.prepared (V5Eliminate.initial P.prepared) t →
    ∃ (D A : Set ℕ) (ready : V5Eliminate.Mask P.prepared → Mem → Prop),
      45 ∈ A ∧ 46 ∈ A ∧ V5ProducerWeight.AlignedPass P ports (V5CeilingPassRAM.ports (readWeight t))
        pass endpoints grid W (RAM.polyBound C E (n + m)) t D A ready

def PassSupplier (pass : Fragment) (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (C E : ℕ) (Q : Polynomial ℕ) : Prop := PassSupplierWith representation pass endpoints grid C E Q

def reservedRepresentation (arenaC arenaE : ℕ) : Representation where
  scaledCell := representation.scaledCell
  scaledAux := representation.scaledAux
  prepared {I} P s := representation.prepared P s ∧
    RAM.polyBound arenaC arenaE (I.n + I.m) < s.index 44 ∧
    s.index 11 = V5ProducerPrepare.offset arenaC arenaE I.n I.m + V5ProducerPrepare.workingBase I.n I.m
  weighted := representation.weighted

def PassSupplierReserved (arenaC arenaE : ℕ) (pass : Fragment) (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (C E : ℕ) (Q : Polynomial ℕ) : Prop :=
  PassSupplierWith (reservedRepresentation arenaC arenaE) pass endpoints grid C E Q

noncomputable def weightStage (pass : Fragment) [pass.FixedAccess] (C E : ℕ) (Q : Polynomial ℕ) : Stage :=
  ⟨boot.seq (V5CeilingLoopRAM.fragment (V5CeilingPassRAM.ports (fun _ => 0)) pass),
    5000 + (C + 8), max 2 (E + 2), Polynomial.C 3 + Q, inferInstance⟩

private theorem weight_sound_with (R : Representation)
    (prep : ∀ {I : Instance} (P : Preparation I true) (s : Mem), R.prepared P s → representation.prepared P s)
    (result : ∀ {I : Instance} (P : Preparation I true) (q : P.prepared.Agent → ℚ) (s : Mem),
      representation.weighted P q s → R.weighted P q s)
    (pass : Fragment) [pass.FixedAccess] (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (C E : ℕ) (Q : Polynomial ℕ)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (supply : PassSupplierWith R pass endpoints grid C E Q) :
    WeightSound R (weightStage pass C E Q) := by
  intro n m hn a b hb W s P hW hs hP hwhole
  have hrep := prep P s hwhole
  change (Polynomial.C 3 + Q).eval _ ≤ W at hW
  simp only [Polynomial.eval_add, Polynomial.eval_C] at hW
  have hthree : 3 ≤ W := by omega
  have hwidth : Width Q a b ≤ W := by
    change Q.eval _ ≤ W
    omega
  obtain ⟨t, hboot, booted⟩ := boot_correct P hP s W hs hthree hrep.2
  have hs11 : 41 ≤ s.index 11 := by
    have h := hrep.2
    have h0 := h.keysHigh
    have h1 := h.keysBeforeImmutable
    have h2 := h.immutableBeforeWorking
    omega
  have hwork : V5ProducerScale.WorkingAt P t := by
    intro i g
    unfold V5ProducerScale.workingCell
    rw [booted.mask, booted.data _ (by omega)]
    exact hrep.1.2 i g
  have hinit := V5ProducerWeight.initial_mask P t hwork
  obtain ⟨D, A, ready, hA, _, aligned⟩ := supply n m hn a b hb W s t P hwidth hboot.safe_end hP hwhole booted hinit
  let loop := V5CeilingPassRAM.ports (readWeight t)
  obtain ⟨r, u, _, hrun, finished, _, hinv⟩ := V5CeilingLoopRAM.ceiling_correct P hP loop D A ready
    (fun q => RAM.ratBits q ≤ W) (RAM.polyBound C E (n + m)) endpoints grid he hg pass aligned.spec
    t aligned.registers hboot.safe_end hinit aligned.tableFree aligned.zero aligned.startReady
  let wp := V5ProducerPrepare.ports (readWeight t)
  have hframe := V5ProducerWeight.static_of_frame wp P t u D A aligned.covers finished.frame
  have indexFrame (j : ℕ) (hj : j = wp.agents ∨ j = wp.originalGoods ∨ j = wp.kept ∨
      j = wp.immutableBase ∨ j = wp.keptBase) : t.index j = s.index j := by
    apply booted.descriptors
    simpa [wp, V5ProducerPrepare.ports, or_left_comm, or_comm] using hj
  have h43 : t.index 43 = s.index 43 := booted.descriptors 43 (by simp)
  have h44 : t.index 44 = s.index 44 := booted.descriptors 44 (by simp)
  have hframe' : V5ProducerScale.StaticFrame wp P s u := by
    refine ⟨fun j hj => (hframe.1 j hj).trans (indexFrame j hj), ?_, ?_⟩
    · intro i g
      have hfu := hframe.2.1 i g
      simp only [V5ProducerScale.immutableCell, wp, V5ProducerPrepare.ports, h43] at hfu ⊢
      have hi := hrep.2.keysBeforeImmutable
      have hk := hrep.2.keysHigh
      exact hfu.trans (booted.data _ (by omega))
    · intro k
      have hfu := hframe.2.2 k
      simp only [V5ProducerScale.keyCell, wp, V5ProducerPrepare.ports, h44] at hfu ⊢
      have hk := hrep.2.keysHigh
      exact hfu.trans (booted.data _ (by omega))
  have hweights (i : P.prepared.Agent) : u.data (readWeight t i.val) = r.weights i := finished.weights i
  have hpost := V5ProducerScale.weighted_of_frame wp P r.weights s u hrep.1 hframe' hweights
  have hbase := finished.frame.index 45 hA
  have hLayout : V5ProducerRoundNative.WeightLayout (readWeight t) P u := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hFloor : V5ProducerRoundNative.TableFloor s := by
        have h0 := hrep.2.keysHigh
        have h1 := hrep.2.keysBeforeImmutable
        exact ⟨by omega, by omega⟩
      exact V5ProducerRoundNative.table_floor_preserved (readWeight t) P s u hFloor hframe'
    · have h0 := booted.flags
      have h1 := booted.factors
      have h2 := booted.weights
      omega
    · simp [readWeight, hbase]
  have hdim : P.prepared.n * P.prepared.m ≤ n * (n + m) := by
    change n * (P.keptCount + n) ≤ n * (n + m)
    have hk := V5Preparation.keptCount_le P hP
    exact Nat.mul_le_mul_left n (by omega)
  have hloop := hrun.mono (V5ProducerWeight.cost_bound C E n m _ hdim)
  have hall := (hboot.seq hloop).mono (V5RamSize.polyBound_add_le 5000 (C + 8) 2 (E + 2) (n + m))
  exact ⟨u, r.weights, hall, hinv.original,
    result P r.weights u (V5ProducerRoundNative.input_of_weight_post (readWeight t) P r.weights u hpost hLayout)⟩

theorem weight_sound (pass : Fragment) [pass.FixedAccess] (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (C E : ℕ) (Q : Polynomial ℕ)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (supply : PassSupplier pass endpoints grid C E Q) :
    WeightSound representation (weightStage pass C E Q) :=
  weight_sound_with representation (fun _ _ h => h) (fun _ _ _ h => h) pass endpoints grid C E Q he hg supply

theorem weight_sound_reserved (arenaC arenaE : ℕ) (pass : Fragment) [pass.FixedAccess]
    (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid) (C E : ℕ) (Q : Polynomial ℕ)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (supply : PassSupplierReserved arenaC arenaE pass endpoints grid C E Q) :
    WeightSound (reservedRepresentation arenaC arenaE) (weightStage pass C E Q) :=
  weight_sound_with (reservedRepresentation arenaC arenaE) (fun _ _ h => h.1) (fun _ _ _ h => h)
    pass endpoints grid C E Q he hg supply

noncomputable def reservedPreparation (arenaC arenaE : ℕ) : Stage := by
  let q := V5ParametricBudgetRAM.setupPoly V5ProducerPrepare.reservePorts arenaC arenaE
  exact ⟨(V5ProducerPrepare.prefix_reserved arenaC arenaE).seq V5PrepareTableRAM.fragment,
    q.eval 1 + 670, max q.natDegree 3, V5ScalarEnvelope.Q, inferInstance⟩

theorem prepare_sound_reserved (arenaC arenaE : ℕ) :
    PrepareSound (reservedRepresentation arenaC arenaE) (reservedPreparation arenaC arenaE) := by
  intro n m hn a b hb W s hW hs hin
  let weight : ℕ → ℕ := fun _ => 0
  obtain ⟨P, u, r, t, _, hpre, hP, hframe, hkey, hwork⟩ :=
    V5ProducerPrepare.run_prefix_reserved arenaC arenaE weight hn a b hb W s hW hs hin
  obtain ⟨v, htable, hrep, hrows, hcols, hcells, hkeys, hi, hw, hvkey,hvwork⟩ :=
    V5ProducerPrepare.tableRun_with_placement_and_key_base weight hb P hP u r t hW hpre.safe_end hframe
  let q := V5ParametricBudgetRAM.setupPoly V5ProducerPrepare.reservePorts arenaC arenaE
  have qclock := OAI.Optimization.LinearProgramming.OracleSpec.eval_le_monomial q (n+m) (by omega)
  have qrun : q.eval (n+m) ≤ RAM.polyBound (q.eval 1) q.natDegree (n+m) :=
    qclock.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have small : RAM.polyBound 450 2 (n+m) ≤ RAM.polyBound 450 3 (n+m) := by
    unfold RAM.polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have total := V5RamSize.polyBound_add_le (q.eval 1) 670 q.natDegree 3 (n+m)
  have hcost : V5ProducerPrepare.bootCost arenaC arenaE n m + RAM.polyBound 110 3 (n+m) +
      RAM.polyBound 110 3 (n+m) ≤ RAM.polyBound (q.eval 1 + 670) (max q.natDegree 3) (n+m) := by
    apply le_trans _ total
    change q.eval (n+m) + RAM.polyBound 450 2 (n+m) + RAM.polyBound 110 3 (n+m) +
      RAM.polyBound 110 3 (n+m) ≤ _
    unfold RAM.polyBound at *
    omega
  refine ⟨v, P, (hpre.seq htable).mono hcost, hP, ⟨hrep, hrows, hcols, hcells, hkeys, hi, hw⟩, ?_, hvwork.trans hwork⟩
  change RAM.polyBound arenaC arenaE (n+m) < v.index 44
  rw [hvkey, hkey]
  unfold V5ProducerPrepare.offset V5ProducerPrepare.keysBase
  omega

theorem ef1_fpo_strongly_polynomial_of_native_pass (pass : Fragment) [pass.FixedAccess]
    (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid) (C E : ℕ) (Q : Polynomial ℕ)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (supply : PassSupplier pass endpoints grid C E Q) :
    ∃ (program : RAM.Program) (P Q : Polynomial ℕ),
      ∀ (n m : ℕ) (hn : 0 < n) (a b : Fin n → Fin m → ℕ)
        (hb : ∀ i g, 0 < b i g),
        let input : List ℚ := (List.ofFn fun i : Fin n =>
          (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten
        let I : Instance := ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
          fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
        ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ) (A : I.Allocation),
          RAM.Trace program (RAM.start [n, m] input) k states ∧
          k ≤ P.eval (n + m) ∧
          (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits input + 1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g : Fin m, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          I.IsEF1 A ∧ I.IsFPO A := by
  let scale := V5ProducerScaleNative.stage
  let prepare := V5ProducerPrepare.concreteStage
  let weight := weightStage pass C E Q
  let finish := V5ProducerRoundNative.concreteStage
  let layout := V5ProducerRound.outputLayout
  have hscale : ScaleSound representation scale := V5ProducerPrepare.scaleSound (fun _ => 0)
  have hround : RoundSound representation finish layout 1 :=
    V5ProducerRoundNative.roundSound_readable _
  have sound := producer_of_stages representation scale prepare weight finish layout 1 hscale
    prepare_sound (weight_sound pass endpoints grid C E Q he hg supply) hround
  exact V5PublicAssembly.assemble_of_producer _ _ _ _ layout 1 sound

theorem ef1_fpo_strongly_polynomial_of_reserved_native_pass (arenaC arenaE : ℕ) (pass : Fragment)
    [pass.FixedAccess] (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (C E : ℕ) (Q : Polynomial ℕ) (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (supply : PassSupplierReserved arenaC arenaE pass endpoints grid C E Q) :
    ∃ (program : RAM.Program) (P Q : Polynomial ℕ),
      ∀ (n m : ℕ) (hn : 0 < n) (a b : Fin n → Fin m → ℕ)
        (hb : ∀ i g, 0 < b i g),
        let input : List ℚ := (List.ofFn fun i : Fin n =>
          (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten
        let I : Instance := ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
          fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
        ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ) (A : I.Allocation),
          RAM.Trace program (RAM.start [n, m] input) k states ∧
          k ≤ P.eval (n + m) ∧
          (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits input + 1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g : Fin m, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          I.IsEF1 A ∧ I.IsFPO A := by
  let scale := V5ProducerScaleNative.stage
  let prepare := reservedPreparation arenaC arenaE
  let weight := weightStage pass C E Q
  let finish := V5ProducerRoundNative.concreteStage
  let layout := V5ProducerRound.outputLayout
  have hscale : ScaleSound (reservedRepresentation arenaC arenaE) scale := V5ProducerPrepare.scaleSound (fun _ => 0)
  have hround : RoundSound (reservedRepresentation arenaC arenaE) finish layout 1 :=
    V5ProducerRoundNative.roundSound_readable (reservedRepresentation arenaC arenaE)
  have sound := producer_of_stages (reservedRepresentation arenaC arenaE) scale prepare weight finish layout 1 hscale
    (prepare_sound_reserved arenaC arenaE) (weight_sound_reserved arenaC arenaE pass endpoints grid C E Q he hg supply) hround
  exact V5PublicAssembly.assemble_of_producer _ _ _ _ layout 1 sound

def addressUpper (C E n m : ℕ) : ℕ := RAM.polyBound C E (n+m)+4096*(n+m+1)^2

private theorem address_le_of_working {I : Instance} (P : Preparation I true) (s t : Mem)
    (C E : ℕ) (hk : P.keptCount ≤ I.m)
    (origin : s.index 11=V5ProducerPrepare.offset C E I.n I.m + V5ProducerPrepare.workingBase I.n I.m)
    (boot : BootAt P s t) :
    t.index 11 ≤ addressUpper C E I.n I.m ∧ t.index 13 ≤ addressUpper C E I.n I.m ∧
      t.index 45 ≤ addressUpper C E I.n I.m ∧ t.index 46+P.prepared.n+1 ≤ addressUpper C E I.n I.m := by
  let n := I.n
  let m := I.m
  let N := n+m+1
  let J := P.prepared
  have hnJ : J.n=n := rfl
  have hmJ : J.m=P.keptCount+n := rfl
  have hp : 0 < N := by dsimp [N]; omega
  have one : 1 ≤ N^2 := Nat.one_le_pow _ _ hp
  have lower : N ≤ N^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide)
  have hn : n ≤ N := by dsimp [N]; omega
  have hm : m ≤ N := by dsimp [N]; omega
  have hJ : J.m ≤ N := by rw [hmJ]; dsimp [N]; omega
  have nprod : n*m ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul hn hm
  have sumprod : n*(m+n) ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul hn (by dsimp [N]; omega)
  have preparedProd : J.n*J.m ≤ N^2 := by rw [pow_two,hnJ]; exact Nat.mul_le_mul hn hJ
  have final : t.index 46+J.n+1 ≤ addressUpper C E n m := by
    rw [boot.rootTape,boot.weights,boot.factors,boot.flags,origin]
    change V5ProducerPrepare.offset C E n m + V5ProducerPrepare.workingBase n m + J.n*J.m +1024 +
      (J.n+J.m)+(J.n+J.m)+J.n+J.n+1 ≤ addressUpper C E n m
    unfold addressUpper V5ProducerPrepare.offset V5ProducerPrepare.workingBase V5ProducerPrepare.immutableBase
      V5ProducerPrepare.keysBase
    change RAM.polyBound C E (n+m) + (41+4*(n*m)+m+n*(m+n)) + J.n*J.m + 1024 +
      (J.n+J.m)+(J.n+J.m)+J.n+J.n+1 ≤ RAM.polyBound C E (n+m)+4096*N^2
    omega
  have rootLe : t.index 46+P.prepared.n+1 ≤ addressUpper C E I.n I.m := final
  have b45 : t.index 45 ≤ t.index 46+P.prepared.n+1 := by rw [boot.rootTape]; omega
  have b13 : t.index 13 ≤ t.index 45 := by rw [boot.weights]; omega
  have b11 : t.index 11 ≤ t.index 13 := by rw [boot.mask,boot.factors,boot.flags]; omega
  exact ⟨b11.trans (b13.trans (b45.trans rootLe)),b13.trans (b45.trans rootLe),b45.trans rootLe,rootLe⟩

theorem boot_address_bound {I : Instance} (P : Preparation I true) (s t : Mem)
    (C E : ℕ) (hk : P.keptCount ≤ I.m) (receipt : (reservedRepresentation C E).prepared P s)
    (boot : BootAt P s t) :
    t.index 11 ≤ addressUpper C E I.n I.m ∧ t.index 13 ≤ addressUpper C E I.n I.m ∧
      t.index 45 ≤ addressUpper C E I.n I.m ∧ t.index 46+P.prepared.n+1 ≤ addressUpper C E I.n I.m :=
  address_le_of_working P s t C E hk receipt.2.2 boot

theorem addressUpper_monomial (C E n m : ℕ) :
    addressUpper C E n m ≤ RAM.polyBound (C+4096) (max E 2) (n+m) :=
  V5RamSize.polyBound_add_le C 4096 E 2 (n+m)

end EF1FPO.V5NativeProducer
