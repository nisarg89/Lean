import EF1FPO.StronglyPolynomial.CeilingLoopRAM
import EF1FPO.StronglyPolynomial.ImbalanceRAM
import EF1FPO.StronglyPolynomial.DeleteScanRAM

/-! Native per-mask ceiling control; only endpoint and grid computations are supplied by the caller. -/

set_option autoImplicit false
namespace EF1FPO.V5CeilingPassRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate

abbrev Mem := Memory ℚ

def ports (weight : ℕ → ℕ) : V5CeilingLoopRAM.Ports := ⟨24, 25, 26, 7, weight⟩

def staysIndex (A : Set ℕ) (j : ℕ) : Prop := j ∈ A ∨ j ∈ ([6, 8, 10, 11, 13, 24, 28] : List ℕ)

structure Stable (J : Instance) (D A : Set ℕ) (m t : Mem) : Prop where
  table : ∀ p, t.data (V5MaskRAM.cell J t p) = m.data (V5MaskRAM.cell J m p)
  index : ∀ j, staysIndex A j → t.index j = m.index j
  data : ∀ j ∈ D, t.data j = m.data j
  zero : t.data 7 = m.data 7

variable {I : Instance} {mode : Bool}

structure Geometry (P : Preparation I mode) (D A : Set ℕ) (R : Mem → Prop) (safe : ℚ → Prop) : Prop where
  readyIndex : ∀ m t, R m → (∀ j, staysIndex A j → t.index j = m.index j) → R t
  size : ∀ m, R m → m.index 28 = P.prepared.n * P.prepared.m
  indices : ∀ j ∈ A, V5ImbalanceRAM.KeptIndex j ∧ V5DeleteScanRAM.protectedIndex j
  dataHigh : ∀ j ∈ D, 24 ≤ j
  zero : safe 0
  one : safe 1
  setup : ∀ s m, R m → V5MaskRAM.Rep P.prepared s m →
    let J := working P.prepared s
    ∃ a : V5ForestRAM.Cells J,
      V5ForestDriverRAM.Layout J a m ∧ V5ForestDriverRAM.Sites J a m ∧
      V5ImbalanceRAM.Alignment J a m ∧ V5ForestDriverRAM.Arithmetic safe J m ∧
      V5ImbalanceRAM.Arithmetic safe (V5ForestBuild.factors J) ∧
      (∀ j ∈ D, ∀ x, j ≠ a.flag x ∧ j ≠ a.weight x) ∧
      (∀ j, staysIndex A j → (V5ForestDriverRAM.result J m).index j = m.index j)

def center (endpoints : V5CeilingStep.Endpoints) (J : Instance) (i : J.Agent) : ℚ :=
  (V5ForestBuild.factors J).rho i * endpoints J (V5ForestBuild.factors J) i

structure EndpointSpec (P : Preparation I mode) (weight : ℕ → ℕ) (D A : Set ℕ)
    (R : Mem → Prop) (safe : ℚ → Prop) (C : ℕ)
    (endpoints : V5CeilingStep.Endpoints) (f : Fragment) : Prop where
  run : ∀ s w m, Invariant P s w → R m → m.AllData safe → m.data 7 = 0 →
    let J := working P.prepared s
    V5ImbalanceRAM.Input (V5ForestBuild.factors J) m →
    m.data 6 = (V5ForestBuild.factors J).phi →
    ∃ t, f.Run safe m C t ∧ Stable J D A m t ∧
      t.data 6 = (V5ForestBuild.factors J).phi ∧
      ∀ i : J.Agent, t.data (weight i.val) = center endpoints J i

structure GridSpec (P : Preparation I mode) (weight : ℕ → ℕ) (D A : Set ℕ)
    (R : Mem → Prop) (safe : ℚ → Prop) (C : ℕ) (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (f : Fragment) : Prop where
  run : ∀ s w m, Invariant P s w → R m → m.AllData safe → m.data 7 = 0 →
    V5MaskRAM.Rep P.prepared s m → m.index 24 = 0 →
    let J := working P.prepared s
    let Φ := (V5ForestBuild.factors J).phi
    let W := grid J (center endpoints J) Φ
    1 < Φ → m.data 6 = Φ → (∀ i : J.Agent, m.data (weight i.val) = center endpoints J i) →
    ∃ t, f.Run safe m C t ∧ Stable J D A m t ∧
      V5DeleteScanRAM.Window J Φ W (t.putIndex 29 (t.index 11)) ∧
      ∀ p, safe (Φ * V5DeleteScanRAM.poweredBid J W p)

def zeroScratch : Fragment := .ofBlock (.op (.const 7 0))
def pivot : Fragment := .ofBlock (.op (.const 0 1))
def route : Fragment := .ofBlock (.op (.addrCopy 29 11))
def stop : Fragment := .ofBlock (.op (.addrConst 25 0))

def fragment (endpoint grid : Fragment) : Fragment :=
  .seq V5ImbalanceRAM.combined (.seq zeroScratch (.seq endpoint (.seq pivot
    (.branch (.scalarLT 0 6) (.seq grid (.seq route V5DeleteScanRAM.fragment)) stop))))

def cost (J : Instance) (E G : ℕ) : ℕ := V5ForestDriverRAM.driverCost J.n J.m +
  V5ImbalanceRAM.cost J.n J.m + 1 + E + 1 + (2 + G + 1 + V5DeleteScanRAM.cost J)

instance fragment_fixedAccess (endpoint grid : Fragment) [endpoint.FixedAccess] [grid.FixedAccess] :
    (fragment endpoint grid).FixedAccess := by
  unfold fragment zeroScratch pivot route stop
  infer_instance

private theorem Stable.trans {J : Instance} {D A : Set ℕ} {m t u : Mem}
    (h : Stable J D A m t) (k : Stable J D A t u) : Stable J D A m u :=
  ⟨fun p => (k.table p).trans (h.table p), fun j hj => (k.index j hj).trans (h.index j hj),
    fun j hj => (k.data j hj).trans (h.data j hj), k.zero.trans h.zero⟩

private theorem protected_kept {A : Set ℕ} {j : ℕ} (h : staysIndex A j)
    (hA : ∀ j ∈ A, V5ImbalanceRAM.KeptIndex j ∧ V5DeleteScanRAM.protectedIndex j) :
    V5ImbalanceRAM.KeptIndex j ∧ V5DeleteScanRAM.protectedIndex j := by
  rcases h with h | h
  · exact hA j h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [V5ImbalanceRAM.KeptIndex, V5DeleteScanRAM.protectedIndex]

private theorem readInput {J : Instance} {f : V5Forest.Factors J} {m t : Mem}
    (inp : V5ImbalanceRAM.Input f m)
    (hi : ∀ j, staysIndex ∅ j → t.index j = m.index j)
    (hd : ∀ j, 24 ≤ j → t.data j = m.data j) : V5ImbalanceRAM.Input f t := by
  have h6 := hi 6 (by simp [staysIndex])
  have h8 := hi 8 (by simp [staysIndex])
  have h10 := hi 10 (by simp [staysIndex])
  have h11 := hi 11 (by simp [staysIndex])
  have h13 := hi 13 (by simp [staysIndex])
  refine ⟨h6.trans inp.cols, h8.trans inp.rows, h11.symm ▸ inp.valHigh, h13.symm ▸ inp.rhoHigh,
    h10.symm ▸ inp.kappaHigh, ?_, ?_, ?_⟩
  · intro i g
    rw [h11, hd _ (by have := inp.valHigh; omega)]
    exact inp.vals i g
  · intro i g hg
    rw [h13, hd _ (by have := inp.rhoHigh; omega)]
    exact inp.rho i g hg
  · intro i g hg
    rw [h10, hd _ (by have := inp.kappaHigh; omega)]
    exact inp.kappa i g hg

private theorem nativePrefix (P : Preparation I mode) (D A : Set ℕ) (R : Mem → Prop)
    (safe : ℚ → Prop) (geom : Geometry P D A R safe) (s : Mask P.prepared) (m : Mem)
    (ready : R m) (mask : V5MaskRAM.Rep P.prepared s m) (zero_m : m.data 7 = 0)
    (safe_m : m.AllData safe) :
    let J := working P.prepared s
    ∃ t u, V5ImbalanceRAM.combined.Run safe m
        (V5ForestDriverRAM.driverCost J.n J.m + V5ImbalanceRAM.cost J.n J.m) t ∧
      zeroScratch.Run safe t 1 u ∧ Stable J D A m u ∧
      V5ImbalanceRAM.Input (V5ForestBuild.factors J) u ∧
      u.data 6 = (V5ForestBuild.factors J).phi := by
  dsimp only
  let J := working P.prepared s
  have setup := geom.setup s m ready mask
  dsimp only at setup
  obtain ⟨a, layout, sites, align, arith, scanarith, disjoint, idx⟩ := setup
  let v := V5ForestDriverRAM.result J m
  have forest := V5ForestDriverRAM.driver_correct layout sites safe_m geom.zero geom.one arith
  have input := V5ImbalanceRAM.driver_input layout sites align
  obtain ⟨t, scan, frame, hphi⟩ := V5ImbalanceRAM.scan_correct input forest.safe_end scanarith
  let u := t.putData 7 0
  have safe_t : t.AllData safe := scan.safe_end
  have clear : zeroScratch.Run safe t 1 u := by
    exact Fragment.Run.ofBlock (Block.Eval.op_const t 7 0 safe_t (safe_t.putData 7 geom.zero))
  have hi (j : ℕ) (hj : staysIndex A j) : u.index j = v.index j :=
    frame.index j (protected_kept hj geom.indices).1
  have hd (j : ℕ) (hj : 24 ≤ j) : u.data j = v.data j :=
    (Memory.putData_ne t (by omega : j ≠ 7) 0).trans (frame.data j (by omega))
  have hbase : u.index 11 = m.index 11 := (hi 11 (by simp [staysIndex])).trans (idx 11 (by simp [staysIndex]))
  refine ⟨t, u, forest.seq scan, clear, ?_, ?_, ?_⟩
  · refine ⟨?_, fun j hj => (hi j hj).trans (idx j hj), ?_, by simp [u, zero_m]⟩
    · intro p
      have high : 24 ≤ V5MaskRAM.cell J m p := by
        unfold V5MaskRAM.cell
        have := align.valuationHigh
        omega
      have same : V5MaskRAM.cell J u p = V5MaskRAM.cell J m p := by simp [V5MaskRAM.cell, hbase]
      rw [same, hd _ high]
      exact V5ForestDriverRAM.driver_data_frame layout sites high (align.disjoint p.1 p.2)
    · intro j hj
      exact (hd j (geom.dataHigh j hj)).trans
        (V5ForestDriverRAM.driver_data_frame layout sites (geom.dataHigh j hj) (disjoint j hj))
  · apply readInput input _ hd
    intro j hj
    exact hi j (Or.inr (hj.resolve_left (by simp)))
  · simpa [u] using hphi

theorem passSpec (P : Preparation I mode) (hP : P.IsPreparation) (weight : ℕ → ℕ)
    (D A : Set ℕ) (R : Mem → Prop) (safe : ℚ → Prop) (E G : ℕ)
    (geom : Geometry P D A R safe) (weight0 : ∀ i : P.prepared.Agent, weight i.val ≠ 0)
    (flag_free : 25 ∉ A) (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (ef gf : Fragment) (ep : EndpointSpec P weight D A R safe E endpoints ef)
    (gp : GridSpec P weight D A R safe G endpoints grid gf) :
    V5CeilingLoopRAM.PassSpec P (ports weight) D A (fun _ => R) safe (cost P.prepared E G)
      (V5CeilingStep.step P.prepared endpoints grid) (fragment ef gf) := by
  constructor
  · intro s w m hw active safe_m
    let J := working P.prepared s
    let f := V5ForestBuild.factors J
    let b := center endpoints J
    let Φ := f.phi
    let W := grid J b Φ
    obtain ⟨p, u, forest, clear, st₁, input, phi₁⟩ :=
      nativePrefix P D A R safe geom s m active.ready active.rep active.zero safe_m
    have zero₁ : u.data 7 = 0 := st₁.zero.trans active.zero
    obtain ⟨t, endpointRun, st₂, phi₂, weights⟩ :=
      ep.run s w u hw (geom.readyIndex _ _ active.ready st₁.index) clear.safe_end zero₁ input phi₁
    let v := t.putData 0 1
    have base_t : t.index 11 = u.index 11 := st₂.index 11 (by simp [staysIndex])
    have high_t : 24 ≤ t.index 11 := base_t.symm ▸ input.valHigh
    have st₃ : Stable J D A t v := by
      refine ⟨?_, fun _ _ => rfl, ?_, by simp [v]⟩
      · intro r
        have hcell : V5MaskRAM.cell J t r ≠ 0 := by unfold V5MaskRAM.cell; omega
        exact Memory.putData_ne t hcell 1
      · intro j hj
        exact Memory.putData_ne t (by have := geom.dataHigh j hj; omega) 1
    have st : Stable J D A m v := (st₁.trans st₂).trans st₃
    have safe_t : t.AllData safe := endpointRun.safe_end
    have pivotRun : pivot.Run safe t 1 v := by
      exact Fragment.Run.ofBlock (Block.Eval.op_const t 0 1 safe_t (safe_t.putData 0 geom.one))
    have safe_v : v.AllData safe := pivotRun.safe_end
    have phi₃ : v.data 6 = Φ := by simpa [v] using phi₂
    have weights₃ (i : J.Agent) : v.data (weight i.val) = b i :=
      (Memory.putData_ne t (weight0 i) 1).trans (weights i)
    have test : (Cond.scalarLT 0 6).test v = decide (1 < Φ) := by
      have h1 : v.data 0 = 1 := by simp [v]
      simp only [Cond.test, h1, phi₃]
    have post (z : Mem) (stable : Stable J D A m z)
        (hr : match V5CeilingStep.step P.prepared endpoints grid s with
          | .inl q => (V5CeilingLoopRAM.guard (ports weight)).test z = false ∧
              ∀ i, z.data (weight i.val) = q i
          | .inr r => (V5CeilingLoopRAM.guard (ports weight)).test z = true ∧
              z.index 26 = V5MaskRAM.cell P.prepared z r ∧ R z) :
        V5CeilingLoopRAM.PassPost P.prepared (ports weight) D A (fun _ => R) s m z
          (V5CeilingStep.step P.prepared endpoints grid s) := by
      refine ⟨fun r => (stable.table r).trans (active.rep r),
        stable.index 11 (by simp [staysIndex]), ?_, stable.zero.trans active.zero,
        ⟨stable.data, fun j hj => stable.index j (Or.inl hj)⟩, ?_⟩
      · exact (stable.index 24 (by simp [staysIndex])).trans active.anchor
      · cases eq : V5CeilingStep.step P.prepared endpoints grid s <;> rw [eq] at hr <;> exact hr
    have prefixRun {z : Mem} {k : ℕ}
        (dispatch : (Fragment.branch (.scalarLT 0 6) (.seq gf (.seq route V5DeleteScanRAM.fragment)) stop).Run
          safe v k z) (hk : k ≤ 2 + G + 1 + V5DeleteScanRAM.cost P.prepared) :
        (fragment ef gf).Run safe m (cost P.prepared E G) z := by
      exact (forest.seq (clear.seq (endpointRun.seq (pivotRun.seq dispatch)))).mono (by
        unfold cost
        change V5ForestDriverRAM.driverCost P.prepared.n P.prepared.m + V5ImbalanceRAM.cost P.prepared.n P.prepared.m +
          (1 + (E + (1 + k))) ≤ _
        omega)
    have candidate_eq : V5CeilingStep.candidate P.prepared endpoints grid s =
        if Φ = 1 then some (.inl b) else (V5Forest.poweredScan J Φ W).map Sum.inr := rfl
    by_cases unit : Φ = 1
    · let z := v.putIndex 25 0
      have stopRun : stop.Run safe v 1 z := Fragment.Run.ofBlock
        (Block.Eval.op_addrConst v 25 0 safe_v (safe_v.putIndex 25 0))
      have dispatch := Fragment.Run.branchFalse (c := Cond.scalarLT 0 6) (by simp [test, unit])
        (.seq gf (.seq route V5DeleteScanRAM.fragment)) stopRun
      have stStop : Stable J D A v z := by
        refine ⟨?_, ?_, fun _ _ => rfl, rfl⟩
        · intro r
          simp [V5MaskRAM.cell, z]
        · intro j hj
          have hn : j ≠ 25 := by
            rcases hj with ha | ha
            · exact fun he => flag_free (he ▸ ha)
            · exact (protected_kept (Or.inr ha : staysIndex A j) geom.indices).2.1
          exact Memory.putIndex_ne v hn 0
      refine ⟨z, prefixRun dispatch (by omega), post z (st.trans stStop) ?_⟩
      have eq : V5CeilingStep.step P.prepared endpoints grid s = .inl b := by
        simp [V5CeilingStep.step, candidate_eq, unit]
        rfl
      rw [eq]
      exact ⟨by simp [V5CeilingLoopRAM.guard, ports, Cond.test, z], weights₃⟩
    · have high : 1 < Φ := lt_of_le_of_ne f.one_le_phi (Ne.symm unit)
      have represented : V5MaskRAM.Rep P.prepared s v :=
        fun p => (st.table p).trans (active.rep p)
      have stopAt : v.index 24 = 0 := (st.index 24 (by simp [staysIndex])).trans active.anchor
      obtain ⟨g, gridRun, stGrid, window, products⟩ := gp.run s w v hw
        (geom.readyIndex _ _ active.ready st.index) pivotRun.safe_end (st.zero.trans active.zero)
        represented stopAt high phi₃ weights₃
      let inputScan := g.putIndex 29 (g.index 11)
      have safe_g : g.AllData safe := gridRun.safe_end
      have routeRun : route.Run safe g 1 inputScan := Fragment.Run.ofBlock
        (Block.Eval.op_addrCopy g 29 11 safe_g (safe_g.putIndex 29 _))
      have stRoute : Stable J D A g inputScan := by
        refine ⟨?_, ?_, fun _ _ => rfl, rfl⟩
        · intro r
          simp [V5MaskRAM.cell, inputScan]
        · intro j hj
          exact Memory.putIndex_ne g (protected_kept hj geom.indices).2.2.2.2.1 (g.index 11)
      obtain ⟨_, _, z, _, scanRun, selected, dataFrame, indexFrame⟩ :=
        V5DeleteScanRAM.scan_correct safe routeRun.safe_end window products
      have stScan : Stable J D A inputScan z := by
        have hbase := indexFrame 11 (by simp [V5DeleteScanRAM.protectedIndex])
        refine ⟨?_, fun j hj => indexFrame j (protected_kept hj geom.indices).2,
          fun j hj => dataFrame j (by have := geom.dataHigh j hj; omega), dataFrame 7 (by decide)⟩
        intro r
        rw [V5MaskRAM.cell, V5MaskRAM.cell, hbase]
        have highScan : 3 ≤ inputScan.index 11 := window.valHigh
        exact dataFrame _ (by omega)
      have stable := ((st.trans stGrid).trans stRoute).trans stScan
      have dispatch := Fragment.Run.branchTrue (c := Cond.scalarLT 0 6) (by simp [test, high])
        (gridRun.seq (routeRun.seq scanRun)) stop
      obtain ⟨res, hres, _⟩ := V5CeilingStep.candidate_correct P hP endpoints grid he hg s w hw
      cases hscan : V5Forest.poweredScan J Φ W with
      | none => simp [candidate_eq, unit, hscan] at hres
      | some r =>
        have eq : V5CeilingStep.step P.prepared endpoints grid s = .inr r := by
          simp [V5CeilingStep.step, candidate_eq, unit, hscan]
          rfl
        have charge : 1 + (G + (1 + V5DeleteScanRAM.cost J)) + 1 ≤
            2 + G + 1 + V5DeleteScanRAM.cost P.prepared := by
          have hcost : V5DeleteScanRAM.cost J = V5DeleteScanRAM.cost P.prepared := rfl
          omega
        refine ⟨z, prefixRun dispatch charge, post z stable ?_⟩
        rw [eq]
        have matchScan : V5DeleteScanRAM.Selected J z (V5Forest.poweredScan J Φ W) := selected
        rw [hscan] at matchScan
        have hflag : z.index 25 = 1 := by simpa using matchScan.1
        have anchor : z.index 24 = 0 := (stable.index 24 (by simp [staysIndex])).trans active.anchor
        exact ⟨by simp [V5CeilingLoopRAM.guard, ports, Cond.test, anchor, hflag],
          matchScan.2 r rfl, geom.readyIndex _ _ active.ready stable.index⟩
  · intro _ _ m _ ready
    exact geom.readyIndex _ _ ready (fun _ _ => rfl)

end EF1FPO.V5CeilingPassRAM
