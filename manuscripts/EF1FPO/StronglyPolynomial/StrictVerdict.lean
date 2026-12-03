import EF1FPO.StronglyPolynomial.StrictCall

/-! Close the ordinary call's exact decision and restore the bracket report. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictVerdict

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open NativePrimitiveNames (strictCount strictNames strictIndex)
open V5NativeExactReadout (decisionSolution reindex)
open V5DecisionSystem (decisionSystem)
open StrictCall (accepts factors bracket Mem)

theorem agrees {J : Instance} (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J)
    (q : ℚ) (i : J.Agent) (h : d.Matches f) (out : V5Exact.Output J.n (strictCount J))
    (ok : V5Exact.Correct (reindex (strictNames J) (decisionSystem f (q : ℝ))) (factors d) out) :
    accepts d i out.paths=true ↔ V5Localize.Decision f i (q : ℝ) := by
  let sol := decisionSolution (strictNames J) out
  have done : V5DecisionAlgorithm.Correct d f q sol := V5NativeExactReadout.decision_solution _ d f h q out ok
  have floor : factors d (strictIndex (.floor : V5DecisionSystem.Primitive J)) =
      (V5DecisionAlgorithm.threshold d)^2 := by
    change V5DecisionAlgorithm.factors d ((strictNames J).decode ((strictNames J).index .floor)) = _
    rw [V5NativeExactReadout.Names.decode_index]
    simp [V5DecisionAlgorithm.factors,V5DecisionAlgorithm.threshold,pow_mul,Nat.mul_comm,pow_succ]
  have prod : ((out.paths i).map (factors d)).prod = sol.products.get i := by
    simpa [sol,decisionSolution] using (ok.product_eq i).symm
  have hleft : 0 ≤ V5DecisionAlgorithm.threshold d := by
    unfold V5DecisionAlgorithm.threshold V5DecisionAlgorithm.base
    exact inv_nonneg.mpr (pow_nonneg ((by norm_num : (0:ℚ) ≤ 2).trans (le_max_left _ _)) _)
  have hright : 0 ≤ sol.products.get i := by
    rw [← prod]
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (V5DecisionAlgorithm.factors_pos d _).le
  simp only [accepts,decide_eq_true_eq,floor,prod,sq_le_sq₀ hleft hright,
    ← V5DecisionAlgorithm.readout_correct h done i, V5DecisionAlgorithm.readout]

theorem run {J : Instance} (d : V5DecisionAlgorithm.Input J) (f : V5Localize.Factors J)
    (q : ℚ) (i : J.Agent) (hd : d.Matches f) (out : V5Exact.Output J.n (strictCount J))
    (ok : V5Exact.Correct (reindex (strictNames J) (decisionSystem f (q : ℝ))) (factors d) out)
    (s m : Mem) (W : ℕ) (slot : Option ℕ) (hist : List ℚ)
    (safe : V5ParametricBracketRAM.Safe W m)
    (zero : ratBits (0:ℚ)≤W) (one : ratBits (1:ℚ)≤W)
    (agent : m.index 550=i.val)
    (point : m.data (m.index 668+i.val)=out.products i)
    (floor : m.data (m.index 610)=V5DecisionAlgorithm.factors d .floor)
    (floorAddr : 64≤ m.index 610)
    (width : ratBits ((out.products i)^2)≤W)
    (spill : 600≤ m.index 704) (cap : 600≤ m.index 690)
    (words : ∀ k<9, m.data (m.index 704+k)=s.data (480+k))
    (indices : ∀ p∈BracketSpill.slots, m.index p.2=s.index p.1)
    (recorder : RecordedRivals.External m slot hist) :
    ∃ u t, ((DecisionReadout.fragment 668).seq (.ofBlock BracketSpill.restore)).Run
      (fun r => ratBits r≤W) m (4*J.n+88) t ∧
      V5ParametricBracketRAM.Report bracket ⟨accepts d i out.paths,V5StrictRecorder.rootAt hist slot⟩ t ∧
      BracketSpill.Restored s u t ∧
      (∀ j, j ∉ ([36,38,483] : List ℕ) → u.data j=m.data j) ∧
      ∀ j, j≠696 → j≠698 → u.index j=m.index j := by

  let sol := decisionSolution (strictNames J) out
  have correct : V5DecisionAlgorithm.Correct d f q sol :=
    V5NativeExactReadout.decision_solution _ d f hd q out ok
  have get : sol.products.get i = out.products i := by simp [sol,decisionSolution]
  obtain ⟨u,decideRun,truth,bool,data,index⟩ := DecisionReadout.run 668 m (fun r => ratBits r≤W) safe zero one
    hd correct i agent (by rw [get]; exact point) floor (by omega) (by rwa [get])
  have bs : u.index 704=m.index 704 := index _ (by decide) (by decide)
  have bc : u.index 690=m.index 690 := index _ (by decide) (by decide)
  have keepWord (j : ℕ) (hj : 600≤j) : u.data j=m.data j := data _ (by simp; omega)
  have wordsU (k : ℕ) (hk : k<9) : u.data (u.index 704+k)=s.data (480+k) := by
    rw [bs,keepWord _ (by omega),words k hk]
  have indexU (p : ℕ×ℕ) (hp : p∈BracketSpill.slots) : u.index p.2=s.index p.1 := by
    have h : p.2≠696 ∧ p.2≠698 := by
      simp only [BracketSpill.slots,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (index p.2 h.1 h.2).trans (indices p hp)
  obtain ⟨t,restoreRun,restored⟩ := BracketSpill.restore_run s u (fun r => ratBits r≤W)
    decideRun.safe_end (by rwa [bs]) (by rwa [bc]) wordsU indexU
  have actual := agrees d f q i hd out ok
  have status : u.data 483=V5ParametricProbe.verdictScalar (accepts d i out.paths) := by
    cases qv : accepts d i out.paths with
    | true => simpa [V5ParametricProbe.verdictScalar,qv] using truth.mpr (actual.mp qv)
    | false =>
      rcases bool with h|h
      · simp [V5ParametricProbe.verdictScalar,qv,h]
      · simp [qv] at actual
        exact (actual (truth.mp h)).elim
  have bFound : t.index 505=m.index 688 := restored.found.trans (index _ (by decide) (by decide))
  have wFound : t.data 486=m.data (m.index 690) := by
    rw [restored.capture,bc,keepWord _ cap]
  refine ⟨u,t,(decideRun.seq (Fragment.Run.ofBlock restoreRun)).mono (by omega),?_,restored,data,index⟩
  refine ⟨restored.verdict.trans status,?_⟩
  have ctr := recorder.2
  cases he : V5StrictRecorder.rootAt hist slot with
  | none =>
    change t.index 505=0
    rw [bFound]
    simpa only [he] using ctr
  | some r =>
    change t.index 505=1 ∧ t.data 486=r
    rw [bFound,wFound]
    simpa only [he] using ctr

end EF1FPO.StronglyPolynomial.StrictVerdict
