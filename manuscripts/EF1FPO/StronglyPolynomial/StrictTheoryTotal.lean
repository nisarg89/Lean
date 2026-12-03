import EF1FPO.StronglyPolynomial.StrictVisitTheory

/-! A complete trajectory exists for every positive rational threshold. The
same scaled centers, controller and first mismatch determine all cuts. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictVisitTheory

open OAI.Optimization.LinearProgramming RAM OracleSpec
open NativePrimitiveNames (strictCount strictIndex strictNames)
open V5NativeShortQuery (source capM)
open V5EllipsoidNativeSearch (horizon)
open V5StrictRecorder.Dialogue
open V5RamSize (Height)

theorem complete {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (r : Fin (strictCount I) → ℚ) (positive : ∀ e, 0 < r e)
    (answer : V5Exact.Paths I.n (strictCount I) → Bool)
    (X : ℕ) (bounded : TrialBudget.Bound (strictCount I) I.n X ExactController.coefficient ExactController.degree)
    (q : ℚ) (hq : 0 < q)
    (A V : ℕ) (hR : ∀ i, Height A (d.rho i)) (hV : ∀ i g, Height V (I.v i g)) :
    let D := strictCount I
    let p := ExactController.program
    let R := roster I.n D
    ∃ (out : V5Exact.Output I.n D) (hist : List (ℚ × Bool)),
      (∃ calls ≤ horizon D (capM I.n), Search.Run p (Search.Strict.center hd r R answer p)
        (probe q) X (answer out.paths) 0 (1,0) calls hist) ∧
      V5Exact.Correct (system f q) r out ∧
      ∀ a yes, (a,yes) ∈ hist → 0 < a ∧ Height (A+(V*(I.m+1)+I.m)) a := by
  let D := strictCount I
  let p := ExactController.program
  let R := roster I.n D
  let center := Search.Strict.center hd r R answer p
  let G := system f q
  let src := source G R
  let ask := V5ExactSearch.query r src
  let M := capM I.n
  let N := horizon D M
  let state := V5SignSearch.searchState ask
  have dim : 2 ≤ D := Nat.le_add_right _ _
  have legal (v a) (h : ask v = .inr a) : V5SignSearch.Failed r M v a :=
    V5ExactSearch.query_sound r positive src v a h
  have sourceMath : V5Exact.TrialSpec G src :=
    V5NativeShortQuery.source_spec G R (V5TightPathsRAM.Universal.covers G)
  have terminal (k : ℕ) (hk : k < N) (hit : V5NativeShortQuery.Payload I.n D)
      (eq : ask (state k).2 = .inl hit) : V5Exact.Correct G r (V5Exact.readout r hit) := by
    let c := (state k).2
    have hc : V5ExactSearch.ShortCenter M c := V5ExactSearch.trajectory_short dim r positive src k hk.le
    have valid : V5ExactSearch.atCenter src c = (src c hc).1 := by
      rw [V5ExactSearch.atCenter,dite_eq_left hc]
    have cmp : V5ExactSearch.firstCut r c (V5ExactSearch.atCenter src c).comparisons = none := by
      cases h : V5ExactSearch.firstCut r c (V5ExactSearch.atCenter src c).comparisons with
      | none => rfl
      | some a => simp [ask,V5ExactSearch.query,c,h] at eq
    have eq' : V5ExactSearch.atCenter src c = hit := by simpa [ask,V5ExactSearch.query,c,cmp] using eq
    have pass := (V5ExactSearch.firstCut_none r c _).mp cmp
    exact V5Exact.packet_correct_at G r c positive src sourceMath hit hc (eq'.symm.trans valid) (eq' ▸ pass)
  have tail_of_hit (offset k : ℕ) (within : k+offset < N) (promise : ∃ a, ask (state (k+offset)).2 = .inl a) :
      ∃ (out : V5Exact.Output I.n D) (hist : List (ℚ × Bool)), (∃ calls ≤ offset+1,
          Search.Run p center (probe q) X (answer out.paths) k (state k) calls hist) ∧
        V5Exact.Correct G r out ∧
        ∀ a yes, (a,yes) ∈ hist → 0 < a ∧ Height (A+(V*(I.m+1)+I.m)) a := by
    induction offset generalizing k with
    | zero =>
      obtain ⟨a,ready⟩ := promise
      have hc : ask (state k).2 = .inl a := by simpa only [Nat.add_zero] using ready
      have hk : k < N := by omega
      obtain ⟨time,last,visit,clock,next,width⟩ := at_center hd r positive answer X bounded q hq k hk A V hR hV
      have act : (center k (state k)).finish last = .inl (answer a.paths) := by
        change (center k (state k)).finish last = (Sum.inl a : Sum _ _).map (fun a => answer a.paths) id
        rw [← hc]
        exact next
      exact ⟨V5Exact.readout r a,_,⟨1,le_rfl,Search.Run.hit visit clock act⟩,terminal k hk a hc,width⟩
    | succ offset ih =>
      have hk : k < N := by omega
      obtain ⟨time,last,visit,clock,next,width⟩ := at_center hd r positive answer X bounded q hq k hk A V hR hV
      cases hc : ask (state k).2 with
      | inl a =>
        have act : (center k (state k)).finish last = .inl (answer a.paths) := by
          change (center k (state k)).finish last = (Sum.inl a : Sum _ _).map (fun a => answer a.paths) id
          rw [← hc]
          exact next
        exact ⟨V5Exact.readout r a,_,⟨1,by omega,Search.Run.hit visit clock act⟩,terminal k hk a hc,width⟩
      | inr cut =>
        have act : (center k (state k)).finish last = .inr cut := by
          change (center k (state k)).finish last = (Sum.inr cut : Sum (V5NativeShortQuery.Payload I.n D) _).map
            (fun a => answer a.paths) id
          rw [← hc]
          exact next
        have walk : state (k+1) = V5SignSearch.advance k (state k) (.inr cut : Sum Bool _) := by
          change V5SignSearch.advance k (state k) (ask (state k).2) = _
          rw [hc]
          rfl
        have prm : ∃ a, ask (state (k+1+offset)).2 = .inl a := by
          rw [show k+1+offset=k+(offset+1) by omega]
          exact promise
        obtain ⟨out,hist,⟨calls,kc,trail⟩,correct,uWidth⟩ := ih (k+1) (by omega) prm
        have after : Search.Run p center (probe q) X (answer out.paths) (k+1)
            (V5SignSearch.advance k (state k) (.inr cut : Sum Bool _)) calls hist := walk ▸ trail
        refine ⟨out,_,⟨calls+1,by omega,Search.Run.cut visit clock act after⟩,correct,?_⟩
        intro a yes hx
        rcases List.mem_append.mp hx with head | tail
        · exact width a yes head
        · exact uWidth a yes tail
  obtain ⟨j,hj,payload,found⟩ :=
    V5SignSearch.adaptive_search dim (by unfold M capM; omega) r positive ask legal
  have hjN : j < N := hj
  obtain ⟨out,hist,⟨calls,count,run⟩,correct,hWidth⟩ := tail_of_hit j 0 (by simpa only [Nat.zero_add] using hjN)
    ⟨payload,by simpa only [Nat.zero_add] using found⟩
  exact ⟨out,hist,⟨calls,count.trans (Nat.succ_le_of_lt hjN),run⟩,correct,hWidth⟩

theorem square_readout {I : Instance} (d : V5DecisionAlgorithm.Input I)
    (f : V5Localize.Factors I) (hd : d.Matches f) (i : I.Agent) (q : ℚ)
    (out : V5Exact.Output I.n (strictCount I))
    (correct : V5Exact.Correct (system f q) (fun e => V5DecisionAlgorithm.factors d ((strictNames I).decode e)) out) :
    (decide (V5DecisionAlgorithm.factors d ((strictNames I).decode (strictIndex .floor)) ≤
      (((out.paths i).map (fun e => V5DecisionAlgorithm.factors d ((strictNames I).decode e))).prod)^2) = true) ↔
      V5Localize.Decision f i (q : ℝ) := by
  let factors := fun e => V5DecisionAlgorithm.factors d ((strictNames I).decode e)
  let p := ((out.paths i).map factors).prod
  let sol := V5NativeExactReadout.decisionSolution (strictNames I) out
  have hc := V5NativeExactReadout.decision_solution (strictNames I) d f hd q out correct
  have verdict : V5DecisionAlgorithm.readout d sol i = true ↔ V5Localize.Decision f i (q : ℝ) :=
    V5DecisionAlgorithm.readout_correct hd hc i
  have eq : sol.products.get i = p := by
    simpa only [sol,V5NativeExactReadout.decisionSolution,Vector.get_ofFn,p,factors] using correct.product_eq i
  have hFloor : V5DecisionAlgorithm.factors d ((strictNames I).decode (strictIndex .floor)) =
      (V5DecisionAlgorithm.threshold d)^2 := by
    rw [show (strictNames I).decode (strictIndex .floor) = .floor from (strictNames I).decode_index .floor]
    simp [V5DecisionAlgorithm.factors,V5DecisionAlgorithm.threshold,two_mul,pow_add,pow_two]
  have T : 0 ≤ V5DecisionAlgorithm.threshold d := by
    apply inv_nonneg.mpr
    exact pow_nonneg ((by norm_num : (0:ℚ) ≤ 2).trans (le_max_left _ _)) _
  have P : 0 ≤ p := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (V5DecisionAlgorithm.factors_pos d _).le
  change (decide (V5DecisionAlgorithm.factors d ((strictNames I).decode (strictIndex .floor)) ≤ p^2) = true) ↔ _
  rw [decide_eq_true_eq,hFloor,sq_le_sq₀ T P,← verdict]
  simp only [V5DecisionAlgorithm.readout,eq,decide_eq_true_eq]

end EF1FPO.StronglyPolynomial.StrictVisitTheory
