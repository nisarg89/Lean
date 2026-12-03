import EF1FPO.StronglyPolynomial.StrictSearchDialogue
import EF1FPO.StronglyPolynomial.PathReader
import EF1FPO.StronglyPolynomial.StrictRootWidth
import EF1FPO.StronglyPolynomial.ExactController
import EF1FPO.StronglyPolynomial.TrialBudget

/-! The strict controller halts along every positive rational probe, including
probes larger than any memory word used by the physical bracketing loop. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictVisitTheory

open OAI.Optimization.LinearProgramming RAM OracleSpec
open V5DecisionSystem (Primitive decisionSystem)
open NativePrimitiveNames (strictCount strictIndex strictNames)
open V5NativeExactReadout (reindex)
open V5NativeShortQuery (source capM centre)
open V5EllipsoidNativeSearch (horizon)
open V5StrictRecorder.Dialogue
open V5RamSize (Height)

abbrev roster (n D : ℕ) := V5TightPathsRAM.Reader.roster n D

noncomputable abbrev system {I : Instance} (f : V5Localize.Factors I) (q : ℚ) :=
  reindex (strictNames I) (decisionSystem f (q : ℝ))

theorem at_center {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (r : Fin (strictCount I) → ℚ) (positive : ∀ e, 0 < r e)
    (answer : V5Exact.Paths I.n (strictCount I) → Bool)
    (X : ℕ) (bounded : TrialBudget.Bound (strictCount I) I.n X ExactController.coefficient ExactController.degree)
    (q : ℚ) (hq : 0 < q) (k : ℕ) (hk : k < horizon (strictCount I) (capM I.n))
    (H M : ℕ) (hR : ∀ i, Height H (d.rho i)) (hV : ∀ i g, Height M (I.v i g)) :
    let G := system f q
    let R := roster I.n (strictCount I)
    let ask := V5ExactSearch.query r (source G R)
    let cur := V5SignSearch.searchState ask k
    let p := ExactController.program
    let center := Search.Strict.center hd r R answer p
    ∃ (elapsed : ℕ) (last : p.Config),
      Search.Visit p center (probe q) k cur elapsed last last.transcript.reverse ∧ elapsed ≤ X ∧
      (center k cur).finish last = (ask cur.2).map (fun t => answer t.paths) id ∧
      (∀ a yes, (a,yes) ∈ Search.observations p center (probe q) k cur last.transcript.reverse →
        0 < a ∧ Height (H+(M*(I.m+1)+I.m)) a) := by
  let D := strictCount I
  let G := system f q
  let R := roster I.n D
  let ask := V5ExactSearch.query r (source G R)
  let cur := V5SignSearch.searchState ask k
  let pow := V5ShortScaleRAM.gridAt D k
  let C := Search.Strict.costBound D k
  let p := ExactController.program
  let center := Search.Strict.center hd r R answer p
  change ∃ (elapsed : ℕ) (last : p.Config),
      Search.Visit p center (probe q) k cur elapsed last last.transcript.reverse ∧ elapsed ≤ X ∧
      (center k cur).finish last = (ask cur.2).map (fun t => answer t.paths) id ∧ _ 
  have dim : 2 ≤ D := Nat.le_add_right _ _
  have srcShort := V5ExactSearch.trajectory_short dim r positive (source G R) k hk.le
  have legal : ∀ z a, ask z = .inr a → V5SignSearch.Failed r (capM I.n) z a :=
    fun z a h => V5ExactSearch.query_sound r positive (source G R) z a h
  have hCenter (e : Fin D) : Height (V5ShortScaleRAM.height D k) (cur.2 e) :=
    V5EllipsoidSqrtBounds.of_size ((V5ShortTrialEnvelope.sign_sizes dim r ask legal k).2 e)
  obtain ⟨z,scaled⟩ := V5ShortScaleRAM.sign_grid ask k
  have costBound (e : Fin D) : |(z e : ℝ)| ≤ C := by
    have eq : ((z e : ℚ) : ℝ) = (2:ℝ)^pow * (cur.2 e : ℝ) := by
      exact_mod_cast (scaled e).symm
    have short : |(cur.2 e : ℝ)| ≤ (2:ℝ)^V5ShortScaleRAM.height D k := by
      exact_mod_cast V5ShortScaleRAM.abs_of_short (hCenter e)
    rw [show (z e : ℝ) = ((z e : ℚ) : ℝ) by exact_mod_cast rfl,eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^pow)]
    unfold C Search.Strict.costBound V5ShortScaleRAM.scale V5ShortScaleRAM.capExp
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left short (by positivity)
  have cPos : 0 < C := by unfold C Search.Strict.costBound V5ShortScaleRAM.scale; positivity
  obtain ⟨y,greatest,elapsed,last,run,clock,halt,valid,recovered,_,_⟩ :=
    ExactController.run p ExactController.coefficient ExactController.degree ExactController.verified
      G z C I.hn cPos costBound
  have runs : Search.Visit p center (probe q) k cur elapsed last last.transcript.reverse :=
    Search.Strict.visit hd r R answer p q hq k cur z elapsed last scaled costBound run halt
  have action : (center k cur).finish last = (ask cur.2).map (fun t => answer t.paths) id :=
    Search.Strict.finish_at hd r R answer p k cur z last y scaled recovered G greatest srcShort
  have time : elapsed ≤ X := clock.trans (bounded.round k hk).2.2.2.2.2.2
  refine ⟨elapsed,last,runs,time,action,?_⟩
  intro a yes membership
  obtain ⟨row,hrow,event⟩ := List.mem_flatMap.mp membership
  have queried : V5NativeCallback.Query I.n row.1 := valid row (by simpa using hrow)
  obtain ⟨req,prec,nums,_,wire⟩ := queried
  have packed : row.1 = V5BoundedNativeTrial.requestWord (req,prec,nums) := wire
  have B := Search.Strict.integerCosts_eq k cur z scaled
  have F := Search.Strict.floor_of_bound (I:=I) C z costBound
  have roots : (center k cur).batches.roots row.1 =
      Controller.strictRoots d C (fun e => z (strictIndex e)) (Search.Strict.sentinel C) (req,prec,nums) := by
    unfold center Search.Strict.center
    dsimp only
    rw [packed,B,Search.Strict.bats_roots hd C _ F]
  have leaf : a ∈ (center k cur).batches.roots row.1 := by
    obtain ⟨root,hr,eq⟩ := List.mem_map.mp event
    have rr : root=a := congrArg Prod.fst eq
    exact rr ▸ hr
  rw [roots] at leaf
  have rho (i : I.Agent) : 0 < d.rho i := Rat.cast_pos.mp (by rw [hd.1 i]; exact f.rho_pos i)
  exact StrictEvaluator.strictRoots_height d C _ _ _ H M rho hR hV a leaf

end EF1FPO.StronglyPolynomial.StrictVisitTheory
