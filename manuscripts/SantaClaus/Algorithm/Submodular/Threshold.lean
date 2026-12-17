import SantaClaus.Algorithm.Submodular.ValueProgram
import SantaClaus.Algorithm.AugmentWords
import SantaClaus.Algorithm.CycleReaders
import SantaClaus.Algorithm.EstimateWords
import Mathlib.Logic.Equiv.Fintype
import Algorithms.SC.Padding
import Algorithms.SC.FiniteFieldElimination

/-! Singleton threshold matching and the precision-independent doubling schedule. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

/-- A covering assignment of one distinct good to every agent. -/
def bottleneck (I : SMInst) (M : Fin I.n ↪ Fin I.m) : ℚ :=
  Finset.univ.inf' ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (fun i => I.v i {M i})

def singletonThreshold (I : SMInst) : ℚ :=
  let candidates := insert 0 (Finset.univ.image (bottleneck I))
  candidates.sup' ⟨0, Finset.mem_insert_self _ _⟩ id

def targetTrials (I : SMInst) : List ℚ :=
  if singletonThreshold I = 0 then [] else
    (List.range (Nat.clog 2 I.m + 1)).map
      (fun j => 2 ^ j * singletonThreshold I)

private theorem bottleneck_le_opt (I : SMInst) (f : Fin I.n ↪ Fin I.m) :
    bottleneck I f ≤ smOpt I := by
  let a : SMAlloc I := fun g =>
    if h : ∃ i : Fin I.n, f i = g then some (Classical.choose h) else none
  apply le_trans _ (smScore_le_smOpt I a)
  refine (le_smScore_iff I a _).mpr (fun i => ?_)
  have hm : f i ∈ smBundle I a i := by
    have h : ∃ j : Fin I.n, f j = f i := ⟨i,rfl⟩
    have hi' : Classical.choose h = i := f.injective (Classical.choose_spec h)
    change f i ∈ Finset.univ.filter (fun g => a g = some i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [a]
    rw [dite_eq_left h, hi']
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans
    ((I.valuation i).monotone (Finset.singleton_subset_iff.mpr hm))

private theorem singleton_sum_bound (I : SMInst) (i : Fin I.n)
    (S : Finset (Fin I.m)) : I.v i S ≤ ∑ g ∈ S, I.v i {g} := by
  simpa [SMInst.v, SMValuation.marginal, (I.valuation i).empty] using
    (I.valuation i).le_marginal_extension ∅ S

private theorem singleton_best (I : SMInst) (a : SMAlloc I)
    (b : ℚ) (hb : 0 < b) (ha : ∀ i, b ≤ I.v i (smBundle I a i)) (i : Fin I.n) :
    ∃ g ∈ smBundle I a i, b / (I.m : ℚ) ≤ I.v i {g} := by
  have hS : (smBundle I a i).Nonempty := by
    by_contra he
    have h := ha i
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at h
    exact (not_le_of_gt hb) (by simpa [SMInst.v, (I.valuation i).empty] using h)
  obtain ⟨g,hg⟩ := hS
  have hm : 0 < (I.m : ℚ) := by exact_mod_cast Nat.zero_lt_of_lt g.isLt
  let q := b / (I.m : ℚ)
  have hq : 0 < q := div_pos hb hm
  by_contra! h
  have hsum : (∑ g ∈ smBundle I a i, I.v i {g}) < ∑ _g ∈ smBundle I a i, q :=
    Finset.sum_lt_sum (fun k hk => (h k hk).le) ⟨g,hg,h g hg⟩
  have hc : ((smBundle I a i).card : ℚ) ≤ I.m := by
    have hm : (smBundle I a i).card ≤ I.m := by
      simpa using (Finset.card_le_univ (s := smBundle I a i))
    exact_mod_cast hm
  have hle : (∑ _g ∈ smBundle I a i, q) ≤ b := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (I.m : ℚ) * q := mul_le_mul_of_nonneg_right hc hq.le
      _ = _ := by dsimp [q]; field_simp
  exact (not_lt_of_ge ((ha i).trans (singleton_sum_bound I i _))) (hsum.trans_le hle)

-- uses: SMValuation.le_marginal_extension smOpt_attained le_smScore_iff
theorem singletonThreshold_bounds (I : SMInst) :
    0 ≤ singletonThreshold I ∧ singletonThreshold I ≤ smOpt I ∧
      smOpt I ≤ (I.m : ℚ) * singletonThreshold I := by
  have hzero : 0 ≤ singletonThreshold I := by
    unfold singletonThreshold
    have hmem : (0 : ℚ) ∈ insert 0 (Finset.univ.image (bottleneck I)) :=
      Finset.mem_insert_self _ _
    exact Finset.le_sup' id hmem
  have hupper : singletonThreshold I ≤ smOpt I := by
    unfold singletonThreshold
    refine Finset.sup'_le _ _ (fun z hz => ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact smOpt_nonneg I
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hz
    exact bottleneck_le_opt I f
  refine ⟨hzero,hupper,?_⟩
  by_cases hopt : smOpt I ≤ 0
  · exact hopt.trans (mul_nonneg (by positivity) hzero)
  have hpos : 0 < smOpt I := lt_of_not_ge hopt
  obtain ⟨a,ha⟩ := smOpt_attained I
  have hval (i : Fin I.n) : smOpt I ≤ I.v i (smBundle I a i) :=
    ha ▸ smScore_le I a i
  choose g hg hvg using singleton_best I a (smOpt I) hpos hval
  have hm : 0 < (I.m : ℚ) := by
    exact_mod_cast Nat.zero_lt_of_lt (g ⟨0,I.hn⟩).isLt
  let f : Fin I.n ↪ Fin I.m := ⟨g, fun i j hij => by
    by_contra hne
    exact (Finset.disjoint_left.mp (smBundle_disjoint I a hne)) (hg i) (by rw [hij]; exact hg j)⟩
  have hf : smOpt I / (I.m : ℚ) ≤ bottleneck I f :=
    (Finset.le_inf'_iff _ _).mpr (fun i _ => hvg i)
  have hz : bottleneck I f ≤ singletonThreshold I := by
    unfold singletonThreshold
    have hmem : bottleneck I f ∈ insert 0 (Finset.univ.image (bottleneck I)) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩)
    exact Finset.le_sup' id hmem
  rw [mul_comm]
  exact (div_le_iff₀ hm).mp (hf.trans hz)

-- uses: singletonThreshold_bounds
theorem trial_good (I : SMInst) (h : 0 < smOpt I) :
    ∃ T ∈ targetTrials I, smOpt I / 2 < T ∧ T ≤ smOpt I := by
  obtain ⟨hthreshold, hlow, hu⟩ := singletonThreshold_bounds I
  have hthreshold' : 0 < singletonThreshold I := by
    by_contra! hz
    exact (not_le_of_gt h) (hu.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz))
  let k := Nat.clog 2 I.m
  let price (j : ℕ) := (2 : ℚ)^j * singletonThreshold I
  have hk : smOpt I ≤ price k := by
    apply hu.trans (mul_le_mul_of_nonneg_right ?_ hthreshold)
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) I.m)
  have hmem (j : ℕ) (hj : j ≤ k) : price j ∈ targetTrials I := by
    simp only [targetTrials, ite_eq_right hthreshold'.ne']
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩
  have hex : ∃ j, smOpt I ≤ price j := ⟨k,hk⟩
  let j := Nat.find hex
  have hj : j ≤ k := Nat.find_min' hex hk
  have hc : smOpt I ≤ price j := Nat.find_spec hex
  by_cases he : price j ≤ smOpt I
  · refine ⟨price j, hmem j hj, ?_, he⟩
    linarith
  have hj0 : 0 < j := by
    by_contra! h0
    have hz : j = 0 := Nat.eq_zero_of_le_zero h0
    exact he (by simpa [price,hz] using hlow)
  let prev := j - 1
  have hpj : prev < j := by dsimp [prev]; omega
  have hp : price prev < smOpt I := lt_of_not_ge (Nat.find_min hex hpj)
  have hnext : prev + 1 = j := by dsimp [prev]; omega
  have hdouble : price j = 2 * price prev := by
    rw [← hnext]
    simp only [price,pow_succ]
    ring
  refine ⟨price prev, hmem prev (hpj.le.trans hj), ?_, hp.le⟩
  linarith

/-- Pad the agent side with unrestricted rows to obtain the square input to
the perfect-matching procedure. -/
def singletonMatrix (I : SMInst) (cutoff : ℚ) (row col : Fin I.m) : ℚ :=
  if within : row.val < I.n then
    if cutoff ≤ I.v ⟨row.val, within⟩ {col} then 1 else 0
  else 1

theorem singletonMatrix_cover (I : SMInst) (cutoff : ℚ) (enough : I.n ≤ I.m) :
    (∃ σ : Equiv.Perm (Fin I.m), ∀ row, 0 < singletonMatrix I cutoff row (σ row)) ↔
      ∃ matching : Fin I.n ↪ Fin I.m, ∀ i, cutoff ≤ I.v i {matching i} := by
  have matrix (row col : Fin I.m) (within : row.val < I.n) :
      0 < singletonMatrix I cutoff row col ↔ cutoff ≤ I.v ⟨row.val, within⟩ {col} := by
    unfold singletonMatrix
    rw [dite_eq_left within]
    split_ifs <;> simp_all
  constructor
  · rintro ⟨σ, accepted⟩
    let matching : Fin I.n ↪ Fin I.m :=
      ⟨σ ∘ Fin.castLE enough, σ.injective.comp (Fin.castLE_injective enough)⟩
    exact ⟨matching, fun i =>
      (matrix (Fin.castLE enough i) (σ (Fin.castLE enough i)) i.isLt).mp
        (accepted (Fin.castLE enough i))⟩
  · rintro ⟨matching, accepted⟩
    obtain ⟨σ, agrees⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE enough) matching
      (Fin.castLE_injective enough) matching.injective
    refine ⟨σ, fun row => ?_⟩
    by_cases within : row.val < I.n
    · have value := accepted ⟨row.val, within⟩
      have row_eq : Fin.castLE enough ⟨row.val, within⟩ = row := Fin.ext rfl
      have selected := (agrees ⟨row.val, within⟩).symm
      rw [row_eq] at selected
      rw [selected] at value
      exact (matrix row (σ row) within).mpr value
    · simp [singletonMatrix, within]

def singletonCutoffs (I : SMInst) : Finset ℚ :=
  (Finset.univ : Finset (Fin I.n × Fin I.m)).image (fun pair => I.v pair.1 {pair.2})

theorem singletonThreshold_eq_max_cutoff (I : SMInst) :
    singletonThreshold I =
      (insert 0 ((singletonCutoffs I).filter fun cutoff =>
        ∃ matching : Fin I.n ↪ Fin I.m, ∀ i, cutoff ≤ I.v i {matching i})).sup'
        ⟨0, Finset.mem_insert_self _ _⟩ id := by
  classical
  let good := (singletonCutoffs I).filter fun cutoff =>
    ∃ matching : Fin I.n ↪ Fin I.m, ∀ i, cutoff ≤ I.v i {matching i}
  let candidates := insert 0 (Finset.univ.image (bottleneck I))
  have candidate_le : candidates ⊆ insert 0 good := by
    intro cutoff member
    obtain equal | derived := Finset.mem_insert.mp member
    · exact Finset.mem_insert.mpr (.inl equal)
    · obtain ⟨matching, _, rfl⟩ := Finset.mem_image.mp derived
      apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨?_, matching, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
      obtain ⟨i, _, attained⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
        ⟨⟨0, I.hn⟩, Finset.mem_univ _⟩ (fun i => I.v i {matching i})
      exact Finset.mem_image.mpr ⟨(i, matching i), Finset.mem_univ _, attained.symm⟩
  change candidates.sup' (⟨0, Finset.mem_insert_self _ _⟩) id =
    (insert 0 good).sup' (⟨0, Finset.mem_insert_self _ _⟩) id
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun cutoff member => Finset.le_sup' _ (candidate_le member))
  · refine Finset.sup'_le _ _ (fun cutoff member => ?_)
    obtain equal | feasible := Finset.mem_insert.mp member
    · exact equal ▸ (singletonThreshold_bounds I).1
    · obtain ⟨_, matching, accepted⟩ := Finset.mem_filter.mp feasible
      have below : cutoff ≤ bottleneck I matching :=
        (Finset.le_inf'_iff _ _).mpr (fun i _ => accepted i)
      have included : bottleneck I matching ∈ candidates :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨matching, Finset.mem_univ _, rfl⟩)
      exact below.trans (Finset.le_sup' id included)

section MatchingProgram

open Complexity ExchangeTree.Writer

private abbrev SquareMatrixInput := Σ size : ℕ, Fin size → Fin size → ℚ

private def squareInput (data : SquareMatrixInput) : Word :=
  pack [natBits data.1, tab (fun row => tab (fun col => ratBits (data.2 row col)))]

private def matchingGuess (solve : Word → Word) (data : SquareMatrixInput) (row : Fin data.1) : ℕ :=
  cappedNat (fieldAt (solve (squareInput data)) row.val) data.1

private def matchingValid (solve : Word → Word) (data : SquareMatrixInput) : Prop :=
  (∀ row, ∃ col, matchingGuess solve data row = col.val ∧ 0 < data.2 row col) ∧
    Function.Injective (matchingGuess solve data)

private theorem matchingValid_sound (solve : Word → Word) (data : SquareMatrixInput)
    (valid : matchingValid solve data) : ∃ σ : Equiv.Perm (Fin data.1), ∀ i, 0 < data.2 i (σ i) := by
  choose column columnValue positive using valid.1
  have injective : Function.Injective column := fun i j same =>
    valid.2 ((columnValue i).trans ((congrArg Fin.val same).trans (columnValue j).symm))
  exact ⟨Equiv.ofBijective column (Finite.injective_iff_bijective.mp injective), positive⟩

private theorem matchingRead {solve : Word → Word} (fp : solve ∈ FP) :
    P squareInput (matchingValid solve) := by
  let m (data : SquareMatrixInput) := data.1
  let e := squareInput
  let matrixWord (data : SquareMatrixInput) :=
    tab (fun row => tab (fun col => ratBits (data.2 row col)))
  have matrixRead : W e matrixWord :=
    ((W.self e).field (N.const 1)).congr fun data => by simp [e, squareInput, matrixWord, fieldAt_pack]
  have sizeRead : N e m := by
    have framed : W e (fun data => pack (List.ofFn (fun row : Fin data.1 =>
        tab (fun col => ratBits (data.2 row col))))) := matrixRead
    exact framed.size.congr fun data => List.length_ofFn
  let rows := ask e m
  let rowSize (entry : Index m) := m entry.1
  have rowRead : W rows (fun entry => tab (fun col => ratBits (entry.1.2 entry.2 col))) := by
    exact ((matrixRead.pull Sigma.fst (ask_outer e m)).field (ask_inner e m)).congr
      fun entry => fieldAt_tab _ _
  have rowSizeRead : N rows rowSize := sizeRead.pull Sigma.fst (ask_outer e m)
  have solveRead : W e (fun data => solve (e data)) := ⟨solve, fp, fun _ => rfl⟩
  have guessRead : N rows (fun entry => matchingGuess solve entry.1 entry.2) :=
    ((solveRead.pull Sigma.fst (ask_outer e m)).field (ask_inner e m)).decode rowSizeRead
  let cols := ask rows rowSize
  have entryRead : Q cols (fun entry => entry.1.1.2 entry.1.2 entry.2) := by
    exact ((rowRead.pull Sigma.fst (ask_outer rows rowSize)).field (ask_inner rows rowSize)).congr
      fun entry => fieldAt_tab _ _
  have leftGuess := guessRead.pull Sigma.fst (ask_outer rows rowSize)
  have edgeRead : P rows (fun entry => ∃ col : Fin (rowSize entry),
      matchingGuess solve entry.1 entry.2 = col.val ∧ 0 < entry.1.2 entry.2 col) := by
    exact ExchangeTree.RouteWords.test rowSizeRead _ ((leftGuess.eq (ask_inner rows rowSize)).and
      ((entryRead.le (Q.const 0)).not.congr fun _ => not_le))
  have noDuplicate : P e (fun data => ∀ i j, matchingGuess solve data i =
      matchingGuess solve data j → i = j) := by
    apply Augment.all_read sizeRead
    apply Augment.all_read rowSizeRead
    have rightGuess : N cols (fun entry => matchingGuess solve entry.1.1 entry.2) := by
      exact ((solveRead.pull Sigma.fst (ask_outer e m)).pull Sigma.fst
        (ask_outer rows rowSize) |>.field (ask_inner rows rowSize)).decode
          (rowSizeRead.pull Sigma.fst (ask_outer rows rowSize))
    have rowIndex := (ask_inner e m).pull Sigma.fst (ask_outer rows rowSize)
    exact (((leftGuess.eq rightGuess).not).or (rowIndex.eq (ask_inner rows rowSize))).congr
      fun entry => by
        constructor
        · intro h same
          exact h.elim (fun different => (different same).elim) Fin.ext
        · intro h
          by_cases same : matchingGuess solve entry.1.1 entry.1.2 =
              matchingGuess solve entry.1.1 entry.2
          · exact Or.inr (congrArg Fin.val (h same))
          · exact Or.inl same
  exact (Augment.all_read sizeRead _ edgeRead).and noDuplicate

theorem perfectMatchingDecision_fp :
    ∃ decideMatching ∈ FP, ∀ (n : ℕ) (matrix : Fin n → Fin n → ℚ),
      (decideMatching (pack [natBits n, tab (fun row => tab (fun col => ratBits (matrix row col)))])
        )[0]?.getD false = true ↔
        ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < matrix i (σ i) := by
  obtain ⟨solve, fp, complete⟩ := perfectMatching_fp
  obtain ⟨check, check_fp, check_exact⟩ := matchingRead fp
  classical
  refine ⟨fun word => [decide (check word)], check_fp.flag_mem_FP, fun n matrix => ?_⟩
  let data : SquareMatrixInput := ⟨n, matrix⟩
  change decide (check (squareInput data)) = true ↔ _
  rw [decide_eq_true_eq, check_exact data]
  constructor
  · exact matchingValid_sound solve data
  · intro feasible
    obtain ⟨σ, positive, output⟩ := complete n matrix feasible
    have returns (row : Fin n) : matchingGuess solve data row = (σ row).val := by
      unfold matchingGuess
      change solve (squareInput data) = _ at output
      rw [output, fieldAt_tab, cappedNat_bits (σ row).isLt.le]
    refine ⟨fun row => ⟨σ row, returns row, positive row⟩, fun i j same => ?_⟩
    exact σ.injective (Fin.ext ((returns i).symm.trans (same.trans (returns j))))


/-- A perfect matching reply that distinguishes a certified feasible
permutation from an infeasible support graph. -/
theorem perfectMatchingReply_fp :
    ∃ reply ∈ FP, ∀ (n : ℕ) (matrix : Fin n → Fin n → ℚ),
      ∃ answer : Option (Equiv.Perm (Fin n)),
        (answer = none ↔ ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < matrix i (σ i)) ∧
        (∀ σ, answer = some σ → ∀ i, 0 < matrix i (σ i)) ∧
        reply (pack [natBits n, tab (fun i => tab (fun j => ratBits (matrix i j)))]) =
          answer.elim (pack [[false]]) (fun σ => pack [[true], tab (fun i => natBits (σ i).val)]) := by
  obtain ⟨solve, fp, complete⟩ := perfectMatching_fp
  obtain ⟨validates, valid_fp, valid_exact⟩ := matchingRead fp
  let success (w : Word) := pack [[true], solve w]
  have success_fp : success ∈ FP := by
    apply mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (frame [true])) (frame_fp fp))
    intro w
    simp [success, pack]
  let reply (w : Word) := if validates w then success w else pack [[false]]
  refine ⟨reply, valid_fp.ite_mem_FP success_fp (constFn_mem_FP _), fun n matrix => ?_⟩
  let data : SquareMatrixInput := ⟨n, matrix⟩
  let word := squareInput data
  by_cases feasible : ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < matrix i (σ i)
  · obtain ⟨σ, positive, computes⟩ := complete n matrix feasible
    have guess (i : Fin n) : matchingGuess solve data i = (σ i).val := by
      unfold matchingGuess
      change solve word = _ at computes
      rw [computes, fieldAt_tab, cappedNat_bits (σ i).isLt.le]
    have detected : validates word := (valid_exact data).mpr
      ⟨fun i => ⟨σ i, guess i, positive i⟩, fun i j equal =>
        σ.injective (Fin.ext ((guess i).symm.trans (equal.trans (guess j))))⟩
    refine ⟨some σ, by simp [feasible], fun τ h => (Option.some.inj h) ▸ positive, ?_⟩
    change reply word = pack [[true], tab (fun i => natBits (σ i).val)]
    have computed : solve word = tab (fun i => natBits (σ i).val) := computes
    simp only [reply, ite_eq_left detected, success, computed]
  · have rejected : ¬ validates word := fun yes =>
      feasible (matchingValid_sound solve data ((valid_exact data).mp yes))
    refine ⟨none, by simp [feasible], ?_, ?_⟩
    · intro _ h
      cases h
    · change reply word = pack [[false]]
      simp [reply, rejected]

end MatchingProgram

section CutoffReader

open Complexity ExchangeTree.Writer FairDivision.Optimization.UniformLaxProgramFP

/-- Read a maximal feasible cutoff by checking every other entry in the finite
table and taking the first maximizer. The zero sentinel ensures nonemptiness
in the singleton-threshold instance. -/
private theorem maximumFeasible_read {α : Type} {e : α → Word} {n : α → ℕ}
    (count : N e n) (cutoff : ∀ a, Fin (n a) → ℚ)
    (candidate : Q (ask e n) (fun u => cutoff u.1 u.2))
    (feasible : ∀ a, Fin (n a) → Prop)
    (decisions : P (ask e n) (fun u => feasible u.1 u.2))
    (exists_feasible : ∀ a, ∃ j, feasible a j) :
    ∃ selected : ∀ a, Fin (n a),
      (∀ a, feasible a (selected a)) ∧
      (∀ a j, feasible a j → cutoff a j ≤ cutoff a (selected a)) ∧
      Q e (fun a => cutoff a (selected a)) := by
  classical
  let best (a : α) (i : Fin (n a)) := feasible a i ∧
    ∀ j, feasible a j → cutoff a j ≤ cutoff a i
  have best_exists (a : α) : ∃ i, best a i := by
    obtain ⟨witness, valid⟩ := exists_feasible a
    let possible := Finset.univ.filter (feasible a)
    obtain ⟨i, included, maximum⟩ := Finset.exists_max_image possible (cutoff a)
      ⟨witness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid⟩⟩
    exact ⟨i, (Finset.mem_filter.mp included).2,
      fun j good => maximum j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩)⟩
  have first_exists (a : α) : ∃ i, best a i ∧ ∀ j, best a j → i.val ≤ j.val := by
    obtain ⟨witness, valid⟩ := best_exists a
    let maximizers := Finset.univ.filter (best a)
    obtain ⟨i, included, first⟩ := Finset.exists_min_image maximizers Fin.val
      ⟨witness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid⟩⟩
    exact ⟨i, (Finset.mem_filter.mp included).2,
      fun j good => first j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩)⟩
  choose selected best_selected least_selected using first_exists
  let rows := ask e n
  let columns (u : Index n) := n u.1
  have columnCount : N rows columns := count.pull Sigma.fst (ask_outer e n)
  let compared := ask rows columns
  have secondFeasible : P compared (fun v => feasible v.1.1 v.2) :=
    (by
      obtain ⟨test, test_fp, test_exact⟩ := decisions
      refine ⟨fun w => test (pair (pairFst (pairFst w)) (pairSnd w)), ?_, ?_⟩
      · exact test_fp.comp (Complexity.mem_FP_pair
          (Complexity.mem_FP_comp Complexity.Cobham.fstBlock_mem_FP Complexity.Cobham.fstBlock_mem_FP)
          Complexity.Cobham.sndBlock_mem_FP)
      · intro v
        simpa only [compared, rows, ask, child, pairFst_pair, pairSnd_pair] using
          test_exact ⟨v.1.1,v.2⟩)
  have firstValue := candidate.pull Sigma.fst (ask_outer rows columns)
  have secondValue : Q compared (fun v => cutoff v.1.1 v.2) := by
    apply candidate.pull (fun v : Index columns => (⟨v.1.1, v.2⟩ : Index n))
    refine ⟨fun w => pair (pairFst (pairFst w)) (pairSnd w), ?_, ?_⟩
    · exact Complexity.mem_FP_pair
        (Complexity.mem_FP_comp Complexity.Cobham.fstBlock_mem_FP Complexity.Cobham.fstBlock_mem_FP)
        Complexity.Cobham.sndBlock_mem_FP
    · intro v
      simp only [compared, rows, ask, child, pairFst_pair, pairSnd_pair]
  have eligible : P rows (fun u => best u.1 u.2) :=
    decisions.and (Augment.all_read columnCount _ (
      ((secondFeasible.not).or (secondValue.le firstValue)).congr fun _ => by tauto))
  have firstRead := count.first best eligible selected best_selected least_selected
  have values := W.table count (fun a j => ratBits (cutoff a j)) candidate
  have word : Q e (fun a => cutoff a (selected a)) := by
    exact (values.field firstRead).congr fun a => fieldAt_tab _ _
  exact ⟨selected, fun a => (best_selected a).1, fun a => (best_selected a).2, word⟩


private theorem pairFields {α : Type} {e x y : α → Word}
    (readX : W e x) (readY : W e y) : W e fun a => pack [x a, y a] := by
  obtain ⟨u, u_fp, exactU⟩ := readX
  obtain ⟨v, v_fp, exactV⟩ := readY
  refine ⟨fun w => pack [u w, v w], ?_, ?_⟩
  · simpa [pack] using Cobham.appendFn_mem_FP (frame_fp u_fp) (frame_fp v_fp)
  · intro a
    simp only [exactU, exactV]

def singletonTable (I : SMInst) : Word :=
  tab fun i : Fin I.n => tab fun g : Fin I.m => ratBits (I.v i {g})

def singletonData (I : SMInst) : Word :=
  pack [List.replicate I.n true, List.replicate I.m true, singletonTable I]

private theorem readSingletonData :
    N singletonData SMInst.n ∧ N singletonData SMInst.m ∧ W singletonData singletonTable := by
  let raw := W.self singletonData
  exact ⟨((raw.field (N.const 0)).length).congr (fun I => by simp [singletonData, fieldAt_pack]),
    ((raw.field (N.const 1)).length).congr (fun I => by simp [singletonData, fieldAt_pack]),
    (raw.field (N.const 2)).congr (fun I => by simp [singletonData, fieldAt_pack])⟩

theorem singletonMatrixReader {α : Type} {e : α → Word} (I : α → SMInst)
    (agents : N e (fun a => (I a).n)) (goods : N e (fun a => (I a).m))
    (table : W e (fun a => singletonTable (I a))) {cutoff : α → ℚ}
    (readCutoff : Q e cutoff) :
    W e (fun a => pack [natBits (I a).m, tab (fun row : Fin (I a).m =>
      tab (fun col : Fin (I a).m => ratBits (singletonMatrix (I a) (cutoff a) row col)))]) := by
  let m (a : α) := (I a).m
  let rows := ask e m
  let colCount (r : Index m) := m r.1
  let entries := ask rows colCount
  let source (p : Index colCount) := p.1.1
  let row (p : Index colCount) := p.1.2
  let col (p : Index colCount) := p.2
  have outer := ask_outer e m
  have outerCol := ask_outer rows colCount
  have colSize : N rows colCount := goods.pull Sigma.fst outer
  have indexRow := (ask_inner e m).pull Sigma.fst outerCol
  have indexCol := ask_inner rows colCount
  have indexAgent := (agents.pull Sigma.fst outer).pull Sigma.fst outerCol
  have cutoffRead := (readCutoff.pull Sigma.fst outer).pull Sigma.fst outerCol
  have tableRead := (table.pull Sigma.fst outer).pull Sigma.fst outerCol
  have within : P entries (fun p => (row p).val < (I (source p)).n) :=
    indexRow.lt indexAgent
  have matrixRead : Q entries (fun p => singletonMatrix (I (source p)) (cutoff (source p)) (row p) (col p)) := by
    apply Q.split within
    · let restrict := fun p : {p : Index colCount // (row p).val < (I (source p)).n} => p.val
      let target := fun p : {p : Index colCount // (row p).val < (I (source p)).n} => entries p.val
      have raw := (tableRead.field indexRow).field indexCol
      have val : Q target (fun p => (I (source p.val)).v ⟨(row p.val).val, p.property⟩ {col p.val}) := by
        refine (raw.pull restrict (W.self target)).congr fun p => ?_
        change fieldAt (fieldAt (singletonTable (I (source p.val))) (row p.val).val) (col p.val).val = _
        rw [singletonTable, ← show (⟨(row p.val).val, p.property⟩ : Fin (I (source p.val)).n).val =
          (row p.val).val from rfl, fieldAt_tab, fieldAt_tab]
      have smaller : P target (fun p => cutoff (source p.val) ≤
          (I (source p.val)).v ⟨(row p.val).val, p.property⟩ {col p.val}) :=
        (cutoffRead.pull restrict (W.self target)).le val
      exact (smaller.choose (Q.const 1) (Q.const 0)).congr fun p => by
        simp only [singletonMatrix, dite_eq_left p.property]
    · exact (Q.const 1).congr fun p => by simp [singletonMatrix, p.property]
  have rowWord : W rows (fun r => tab fun c : Fin (colCount r) =>
      ratBits (singletonMatrix (I r.1) (cutoff r.1) r.2 c)) :=
    W.table colSize _ matrixRead
  have matrixWord : W e (fun a => tab (fun r : Fin (m a) => tab fun c : Fin (m a) =>
      ratBits (singletonMatrix (I a) (cutoff a) r c))) :=
    W.table goods _ rowWord
  exact pairFields goods.bits matrixWord

private theorem readCutoffFeasible {α : Type} {e : α → Word} (I : α → SMInst)
    (agents : N e (fun a => (I a).n)) (goods : N e (fun a => (I a).m))
    (table : W e (fun a => singletonTable (I a))) {cutoff : α → ℚ}
    (readCutoff : Q e cutoff) :
    P e fun a => cutoff a = 0 ∨
      ∃ matching : Fin (I a).n ↪ Fin (I a).m, ∀ i, cutoff a ≤ (I a).v i {matching i} := by
  let m (a : α) := (I a).m
  have argument := singletonMatrixReader I agents goods table readCutoff
  obtain ⟨test, test_fp, test_exact⟩ := perfectMatchingDecision_fp
  obtain ⟨build, build_fp, build_exact⟩ := argument
  have matchingTest : P e (fun a => ∃ σ : Equiv.Perm (Fin (m a)),
      ∀ r, 0 < singletonMatrix (I a) (cutoff a) r (σ r)) := by
    refine ⟨_, FPPred.getBit (mem_FP_comp build_fp test_fp) (UnaryFn.const 0), fun a => ?_⟩
    simpa only [Function.comp_apply, build_exact a] using
      test_exact (m a) (singletonMatrix (I a) (cutoff a))
  have enough := (goods.lt agents).not
  have feasible : P e (fun a => ∃ matching : Fin (I a).n ↪ Fin (I a).m,
      ∀ i, cutoff a ≤ (I a).v i {matching i}) := by
    refine (enough.and matchingTest).congr fun a => ?_
    constructor
    · rintro ⟨h, matching⟩
      exact (singletonMatrix_cover (I a) (cutoff a) (by omega)).mp matching
    · rintro ⟨matching, valid⟩
      have h : (I a).n ≤ (I a).m := by simpa using Fintype.card_le_of_embedding matching
      exact ⟨by omega, (singletonMatrix_cover (I a) (cutoff a) h).mpr ⟨matching, valid⟩⟩
  have zero : P e (fun a => cutoff a = 0) :=
    ((readCutoff.le (Q.const 0)).and ((Q.const 0).le readCutoff)).congr
      fun _ => ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
  exact zero.or feasible

private def cutoffAt (I : SMInst) (j : Fin (I.n * I.m + 1)) : ℚ :=
  if h : j = 0 then 0 else let k := j.pred h; I.v k.divNat {k.modNat}

private theorem singletonRead : Q singletonData singletonThreshold := by
  obtain ⟨agents, goods, table⟩ := readSingletonData
  let n (I : SMInst) := I.n * I.m + 1
  let e := singletonData
  let entries := ask e n
  have count : N e n := (agents.mul goods).add (N.const 1)
  have outer := ask_outer e n
  have index := ask_inner e n
  have goodsRead := goods.pull Sigma.fst outer
  have tableRead := table.pull Sigma.fst outer
  have countBefore := index.sub (N.const 1)
  have isZero : P entries (fun p => p.2 = 0) := (index.eq (N.const 0)).congr
    fun _ => ⟨fun h => Fin.ext (by simpa using h), fun h => by simpa using congrArg Fin.val h⟩
  have cutoff : Q entries (fun p => cutoffAt p.1 p.2) := by
    apply Q.split isZero
    · exact (Q.const 0).congr fun p => by simp [cutoffAt, p.property]
    · let restrict := fun p : {p : Index n // p.2 ≠ 0} => p.val
      let target := fun p : {p : Index n // p.2 ≠ 0} => entries p.val
      have raw := (tableRead.field (countBefore.div goodsRead)).field (countBefore.mod goodsRead)
      refine (raw.pull restrict (W.self target)).congr fun p => ?_
      let k := p.val.2.pred p.property
      have row : (k.divNat).val = (p.val.2.val - 1) / p.val.1.m := by
        simp [k, Fin.divNat]
      have col : (k.modNat).val = (p.val.2.val - 1) % p.val.1.m := by
        simp [k, Fin.modNat]
      change fieldAt (fieldAt (singletonTable p.val.1) ((p.val.2.val - 1) / p.val.1.m))
        ((p.val.2.val - 1) % p.val.1.m) = ratBits (cutoffAt p.val.1 p.val.2)
      rw [← row, ← col, singletonTable, fieldAt_tab, fieldAt_tab,
        cutoffAt, dite_eq_right p.property]
  let possible (I : SMInst) (j : Fin (n I)) := cutoffAt I j = 0 ∨
    ∃ matching : Fin I.n ↪ Fin I.m, ∀ i, cutoffAt I j ≤ I.v i {matching i}
  have test : P entries (fun p => possible p.1 p.2) :=
    readCutoffFeasible Sigma.fst (agents.pull Sigma.fst outer) (goods.pull Sigma.fst outer)
      tableRead cutoff
  obtain ⟨pick, valid, maximal, computes⟩ :=
    maximumFeasible_read count cutoffAt cutoff possible test
      (fun I => ⟨0, Or.inl (by simp [cutoffAt])⟩)
  apply computes.congr
  intro I
  rw [singletonThreshold_eq_max_cutoff]
  apply le_antisymm
  · rcases valid I with zero | witness
    · rw [zero]
      exact Finset.le_sup' id (Finset.mem_insert_self _ _)
    · by_cases h : pick I = 0
      · rw [cutoffAt, dite_eq_left h]
        exact Finset.le_sup' id (Finset.mem_insert_self _ _)
      · let k := (pick I).pred h
        have member : cutoffAt I (pick I) ∈ singletonCutoffs I :=
          Finset.mem_image.mpr ⟨(k.divNat, k.modNat), Finset.mem_univ _,
            by simp [cutoffAt, h, k]⟩
        have good : cutoffAt I (pick I) ∈ (singletonCutoffs I).filter
            (fun q => ∃ matching : Fin I.n ↪ Fin I.m, ∀ i, q ≤ I.v i {matching i}) :=
          Finset.mem_filter.mpr ⟨member, witness⟩
        exact Finset.le_sup' id (Finset.mem_insert_of_mem good)
  · refine Finset.sup'_le _ _ (fun q h => ?_)
    rcases Finset.mem_insert.mp h with h | h
    · subst q
      simpa [cutoffAt] using maximal I (0 : Fin (n I)) (Or.inl (by simp [cutoffAt]))
    · obtain ⟨member, witness⟩ := Finset.mem_filter.mp h
      obtain ⟨⟨i, g⟩, _, rfl⟩ := Finset.mem_image.mp member
      let k : Fin (I.n * I.m) := finProdFinEquiv (i, g)
      have value : cutoffAt I k.succ = I.v i {g} := by
        have h : (finProdFinEquiv.symm k : Fin I.n × Fin I.m) = (i, g) :=
          finProdFinEquiv.symm_apply_apply (i, g)
        rw [finProdFinEquiv_symm_apply] at h
        simp only [cutoffAt, dite_eq_right (Fin.succ_ne_zero k), Fin.pred_succ]
        rcases Prod.mk.inj h with ⟨hi, hg⟩
        rw [hi, hg]
      exact value ▸ maximal I k.succ (Or.inr (value.symm ▸ witness))


private theorem trialScheduleRead : W singletonData (fun I => pack [
    ratBits (singletonThreshold I), pack ((targetTrials I).map ratBits)]) := by
  obtain ⟨_, goods, _⟩ := readSingletonData
  have count : N singletonData (fun I => Nat.clog 2 I.m + 1) := by
    have h : N singletonData (fun I => Nat.clog 2 I.m) := by
      refine ((goods.sub (N.const 1)).bits.length).congr fun I => ?_
      rw [natBits, Nat.size_eq_bits_len]
      apply eq_of_forall_ge_iff
      intro k
      rw [Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
      have positive : 0 < 2 ^ k := by positivity
      omega
    exact h.add (N.const 1)
  let steps (I : SMInst) := Nat.clog 2 I.m + 1
  let e := singletonData
  have factor := SantaClaus.Estimate.two_power (ask_inner e steps)
  have threshold := singletonRead.pull Sigma.fst (ask_outer e steps)
  have trials : W e (fun I => pack ((List.range (steps I)).map
      (fun j => ratBits (2 ^ j * singletonThreshold I)))) := by
    refine (W.table (n := steps) count (fun I j =>
      ratBits ((2 : ℚ) ^ j.val * singletonThreshold I)) (factor.mul threshold)).congr fun I => ?_
    unfold tab
    congr 1
    apply List.ext_getElem (by simp [steps])
    intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have zero : P e (fun I => singletonThreshold I = 0) :=
    ((singletonRead.le (Q.const 0)).and ((Q.const 0).le singletonRead)).congr
      fun _ => ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
  apply pairFields singletonRead
  apply SantaClaus.Estimate.word_cases zero
  · exact ⟨fun _ => [], constFn_mem_FP [], fun I => by simp [targetTrials, I.property, pack]⟩
  · exact (trials.pull Subtype.val (W.self _)).congr
      fun I => by simp [targetTrials, I.property, steps, Function.comp_def]

end CutoffReader


section DimensionPadding

open Complexity

private theorem paddedFrame (x y : Word) :
    frameBody (frame x ++ y) = x ∧ frameRest (frame x ++ y) = y := by
  have size : frameSize (frame x ++ y) = x.length := by
    unfold frameSize frame
    rw [List.append_assoc, List.takeWhile_append_of_pos (by simp)]
    simp
  unfold frameBody frameRest
  rw [size, frame, List.append_assoc, ← List.drop_drop, List.drop_left' (by simp)]
  simp

private def paddedDimensions (n m : ℕ) : Word :=
  let original := pack [natBits n, natBits m]
  let first := frame original ++ List.replicate n true
  frame first ++ List.replicate m true

private theorem paddedDimensions_program :
    ∃ (M : Machine) (C d : ℕ), ∀ (n m : ℕ),
      Runs M (pack [natBits n, natBits m]) (paddedDimensions n m)
        ((C : ℝ) * ((n : ℝ) + m + 1) ^ d) := by
  let getN (w : Word) := fieldAt w 0
  let getM (w : Word) := fieldAt (frameBody w) 1
  have fpN : getN ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have fpM : getM ∈ FP := fieldAt_fp frameBody_fp (UnaryFn.const 1)
  obtain ⟨readN, Cn, dn, computesN⟩ := runs_of_fp fpN
  obtain ⟨readM, Cm, dm, computesM⟩ := runs_of_fp fpM
  let D := max (max dn dm) 1
  refine ⟨compose (SantaClaus.retain (compose readN decodeUnary))
    (SantaClaus.retain (compose readM decodeUnary)),
    Cn * 3 ^ dn + Cm * 6 ^ dm + 80, D, fun n m => ?_⟩
  let original := pack [natBits n, natBits m]
  let first := frame original ++ List.replicate n true
  have readN_exact : getN original = natBits n := by simp [getN, original, fieldAt_pack]
  have readM_exact : getM first = natBits m := by
    simp [getM, first, original, (paddedFrame _ _).1, fieldAt_pack]
  have hN := computesN original
  have hM := computesM first
  rw [readN_exact] at hN
  rw [readM_exact] at hM
  have full := ((hN.comp (decodeUnary_bits n)).retain).comp ((hM.comp (decodeUnary_bits m)).retain)
  apply full.mono
  have nbits : (natBits n).length ≤ n := by
    rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  have mbits : (natBits m).length ≤ m := by
    rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_two_pow_self
  let L := (n : ℝ) + m + 1
  have base : 1 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have header : original.length = (2 * (natBits n).length + 1) + (2 * (natBits m).length + 1) := by
    simp [original, pack, frame]
    omega
  have inputLength : first.length = 2 * original.length + 1 + n := by
    simp [first, frame]
    omega
  have nbits' : ((natBits n).length : ℝ) ≤ n := by exact_mod_cast nbits
  have mbits' : ((natBits m).length : ℝ) ≤ m := by exact_mod_cast mbits
  have header' : (original.length : ℝ) ≤ 2 * L := by
    rw [header]
    push_cast
    dsimp [L]
    linarith
  have first' : (first.length : ℝ) ≤ 5 * L := by
    rw [inputLength]
    push_cast
    dsimp [L] at *
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have timeN : (Cn : ℝ) * ((original.length : ℝ) + 1) ^ dn ≤
      (Cn : ℝ) * 3 ^ dn * L ^ D := by
    calc
      _ ≤ (Cn : ℝ) * (3 * L) ^ dn := by
        gcongr
        linarith
      _ = (Cn : ℝ) * 3 ^ dn * L ^ dn := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  have timeM : (Cm : ℝ) * ((first.length : ℝ) + 1) ^ dm ≤
      (Cm : ℝ) * 6 ^ dm * L ^ D := by
    calc
      _ ≤ (Cm : ℝ) * (6 * L) ^ dm := by
        gcongr
        linarith
      _ = (Cm : ℝ) * 6 ^ dm * L ^ dm := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  have basePow : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ base (le_max_right (max dn dm) 1)
  push_cast
  change _ ≤ ((Cn : ℝ) * 3 ^ dn + (Cm : ℝ) * 6 ^ dm + 80) * L ^ D
  have overhead := mul_le_mul_of_nonneg_left basePow (show (0 : ℝ) ≤ 80 by norm_num)
  dsimp [L] at *
  linarith only [timeN, timeM, overhead, nbits', mbits', header', first',
    Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

end DimensionPadding


section SingletonWire

open Complexity ExchangeTree.Writer FairDivision.Optimization.UniformLaxProgramFP

private def singletonCarry (n m : ℕ) : Word :=
  pack [List.replicate n true, List.replicate m true]

private def singletonPackets (n m : ℕ) : List Word :=
  List.ofFn fun j : Fin (n * m) => valuePacket j.divNat {j.modNat}

private def singletonAnswers (I : SMInst) : List Word :=
  List.ofFn fun j : Fin (I.n * I.m) => ratBits (I.v j.divNat {j.modNat})

private theorem packNatMask {α : Type} {e : α → Word} {n k : α → ℕ}
    (size : N e n) (index : N e k) :
    W e (fun a => List.ofFn (fun j : Fin (n a) => decide (j.val = k a))) := by
  let test := (ask_inner e n).eq (index.pull Sigma.fst (ask_outer e n))
  obtain ⟨count, count_fp, count_exact⟩ := size
  obtain ⟨check, check_fp, check_exact⟩ := test
  refine ⟨emit count (fun w => [decide (check w)]), emit_fp count_fp check_fp.flag_mem_FP, fun a => ?_⟩
  change (List.range (count (e a))).flatMap (fun j => [decide (check (child (e a) j))]) =
    List.ofFn (fun j : Fin (n a) => decide (j.val = k a))
  rw [count_exact]
  have enum : List.range (n a) = (List.finRange (n a)).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [enum, List.flatMap_map, List.ofFn_eq_map]
  calc
    _ = (List.finRange (n a)).flatMap (fun j => [decide (j.val = k a)]) := by
      apply List.flatMap_congr
      intro j _
      change [decide (check (ask e n ⟨a, j⟩))] = [decide (j.val = k a)]
      exact congrArg (fun b => [b]) (decide_eq_decide.mpr (check_exact ⟨a,j⟩))
    _ = _ := by
      rw [← List.flatMap_singleton' ((List.finRange (n a)).map (fun j => decide (j.val = k a))),
        List.flatMap_map]

private theorem singletonPacketReader {α : Type} {e : α → Word} {n m : α → ℕ}
    (agents : N e n) (goods : N e m) :
    W e (fun a => pack (singletonPackets (n a) (m a))) := by
  let size (a : α) := n a * m a
  let entries := ask e size
  have count : N e size := agents.mul goods
  have entry := ask_inner e size
  have width := goods.pull Sigma.fst (ask_outer e size)
  have agent : N entries (fun p => (p.2.divNat).val) := entry.div width
  have good : N entries (fun p => (p.2.modNat).val) := entry.mod width
  have mask := packNatMask width good
  apply W.table count
  exact (pairFields agent.bits mask).congr fun p => by
    simp only [valuePacket, Finset.mem_singleton]
    congr 2

private theorem singletonStartup :
    ∃ (M : Machine) (C d : ℕ), ∀ n m : ℕ,
      Runs M (pack [natBits n, natBits m]) (branchInput (decide (0 < n * m))
        (pack [singletonCarry n m, pack (singletonPackets n m)]))
        ((C : ℝ) * ((n : ℝ) + m + 1) ^ d) := by
  let e (nm : ℕ × ℕ) := paddedDimensions nm.1 nm.2
  let n := Prod.fst (α := ℕ) (β := ℕ)
  let m := Prod.snd (α := ℕ) (β := ℕ)
  have readN : W e (fun nm => List.replicate (n nm) true) := by
    refine ⟨frameRest ∘ frameBody, mem_FP_comp frameBody_fp frameRest_fp, fun nm => ?_⟩
    simp [e, n, paddedDimensions, (paddedFrame _ _).1, (paddedFrame _ _).2]
  have readM : W e (fun nm => List.replicate (m nm) true) := by
    refine ⟨frameRest, frameRest_fp, fun nm => ?_⟩
    simp [e, m, paddedDimensions, (paddedFrame _ _).2]
  have countN : N e n := readN.length.congr fun _ => List.length_replicate
  have countM : N e m := readM.length.congr fun _ => List.length_replicate
  have packets := singletonPacketReader countN countM
  have carry : W e (fun nm => singletonCarry nm.1 nm.2) := pairFields readN readM
  have flag : W e (fun nm => [decide (0 < n nm * m nm)]) := by
    obtain ⟨test, test_fp, test_exact⟩ := (N.const 0).lt (countN.mul countM)
    exact ⟨_, test_fp.flag_mem_FP, fun nm =>
      congrArg (fun b => [b]) (decide_eq_decide.mpr (test_exact nm))⟩
  obtain ⟨format, format_fp, format_exact⟩ := pairFields flag (pairFields carry packets)
  obtain ⟨Prepare, A, a, prepare⟩ := paddedDimensions_program
  obtain ⟨Format, B, b, hFormat⟩ := runs_of_fp format_fp
  let D := max (max a b) 1
  refine ⟨compose Prepare Format, A + B * 13 ^ b + 13, D, fun n m => ?_⟩
  let L := (n : ℝ) + m + 1
  have base : 1 ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have hlen : ((paddedDimensions n m).length : ℝ) ≤ 12 * L := by
    have natLen (k : ℕ) : (natBits k).length ≤ k := by
      rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.lt_two_pow_self
    have nb := (show ((natBits n).length : ℝ) ≤ n by exact_mod_cast natLen n)
    have mb := (show ((natBits m).length : ℝ) ≤ m by exact_mod_cast natLen m)
    have len : (paddedDimensions n m).length =
        8 * (natBits n).length + 8 * (natBits m).length + 2*n + m + 11 := by
      simp [paddedDimensions, pack, frame]
      omega
    have len' : ((paddedDimensions n m).length : ℝ) =
        8 * (natBits n).length + 8 * (natBits m).length + 2*n + m + 11 := by
      exact_mod_cast len
    dsimp [L]
    linarith
  have hFmt := hFormat (paddedDimensions n m)
  rw [show format (paddedDimensions n m) = _ from format_exact (n,m)] at hFmt
  have full := (prepare n m).comp hFmt
  apply full.mono
  have timer : (B : ℝ) * ((paddedDimensions n m).length + 1 : ℝ) ^ b ≤
      (B : ℝ) * 13 ^ b * L ^ D := by
    calc
      _ ≤ (B : ℝ) * (13 * L) ^ b := by gcongr; linarith
      _ = (B : ℝ) * 13 ^ b * L ^ b := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  have start : (A : ℝ) * L ^ a ≤ (A : ℝ) * L ^ D := by
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  have overhead : L ≤ L ^ D := by
    simpa only [pow_one] using pow_le_pow_right₀ base (le_max_right (max a b) 1)
  push_cast
  change _ ≤ ((A : ℝ) + B * 13 ^ b + 13) * L ^ D
  dsimp [L] at *
  linarith only [start, timer, hlen, overhead, base]


private def singletonPostInput (I : SMInst) : Word :=
  pack [singletonCarry I.n I.m, pack (singletonAnswers I)]

private theorem singletonPostReader : W singletonPostInput singletonData := by
  let e := singletonPostInput
  let n := SMInst.n
  let m := SMInst.m
  have dims := (W.self e).field (N.const 0)
  have nword : W e (fun I => List.replicate I.n true) :=
    (dims.field (N.const 0)).congr fun I => by simp [e, singletonPostInput, singletonCarry, fieldAt_pack]
  have mword : W e (fun I => List.replicate I.m true) :=
    (dims.field (N.const 1)).congr fun I => by simp [e, singletonPostInput, singletonCarry, fieldAt_pack]
  have agents : N e n := nword.length.congr fun _ => List.length_replicate
  have goods : N e m := mword.length.congr fun _ => List.length_replicate
  have answers : W e (fun I => pack (singletonAnswers I)) :=
    ((W.self e).field (N.const 1)).congr fun I => by simp [e, singletonPostInput, fieldAt_pack]
  let rows := ask e n
  let colCount (r : Index n) := m r.1
  let cols := ask rows colCount
  have outer := ask_outer e n
  have outerCol := ask_outer rows colCount
  have colSize : N rows colCount := goods.pull Sigma.fst outer
  have width := colSize.pull Sigma.fst outerCol
  have indexRow := (ask_inner e n).pull Sigma.fst outerCol
  have indexCol := ask_inner rows colCount
  have flatRead := (answers.pull Sigma.fst outer).pull Sigma.fst outerCol
  have valueRead : Q cols (fun p => p.1.1.v p.1.2 {p.2}) := by
    refine (flatRead.field ((indexRow.mul width).add indexCol)).congr fun p => ?_
    let j : Fin (p.1.1.n * p.1.1.m) := finProdFinEquiv (p.1.2, p.2)
    have k : j.val = p.1.2.val * p.1.1.m + p.2.val := by
      change p.2.val + p.1.1.m * p.1.2.val = _
      rw [Nat.mul_comm p.1.1.m, Nat.add_comm]
    change fieldAt (pack (singletonAnswers p.1.1))
      (p.1.2.val * p.1.1.m + p.2.val) = _
    rw [← k, singletonAnswers]
    change fieldAt (tab (fun j : Fin (p.1.1.n * p.1.1.m) =>
      ratBits (p.1.1.v j.divNat {j.modNat}))) j.val = _
    rw [fieldAt_tab]
    have eq : (finProdFinEquiv.symm j : Fin p.1.1.n × Fin p.1.1.m) = (p.1.2, p.2) :=
      finProdFinEquiv.symm_apply_apply _
    rw [finProdFinEquiv_symm_apply] at eq
    rcases Prod.mk.inj eq with ⟨hi, hg⟩
    rw [hi, hg]
  have rowRead : W rows (fun p => tab (fun j : Fin (colCount p) => ratBits (p.1.v p.2 {j}))) :=
    W.table colSize _ valueRead
  have table : W e singletonTable := W.table agents _ rowRead
  obtain ⟨N, N_fp, N_exact⟩ := nword
  obtain ⟨M, M_fp, M_exact⟩ := mword
  obtain ⟨T, T_fp, T_exact⟩ := table
  refine ⟨fun w => pack [N w, M w, T w], ?_, fun I => ?_⟩
  · simpa [pack] using Cobham.appendFn_mem_FP (frame_fp N_fp)
      (Cobham.appendFn_mem_FP (frame_fp M_fp) (frame_fp T_fp))
  · change pack [N (e I), M (e I), T (e I)] = singletonData I
    simp only [N_exact, M_exact, T_exact, singletonData]

private theorem singletonPostProgram {output : SMInst → Word}
    (read : W singletonData output) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ I : SMInst,
      OracleRuns P (valueOracle I) (singletonPostInput I) (output I) 0
        ((C : ℝ) * ((singletonPostInput I).length + 1 : ℝ) ^ d) := by
  obtain ⟨format, format_fp, format_exact⟩ := read.pull (fun I => I) singletonPostReader
  obtain ⟨P, C, d, hP⟩ := OracleProgram.implementPure format_fp
  exact ⟨P, C, d, fun I => by simpa only [format_exact I] using hP (valueOracle I) (singletonPostInput I)⟩

end SingletonWire

section SingletonCost

open Complexity

private theorem singletonPackets_reply (I : SMInst) :
    List.Forall₂ (fun request reply => valueOracle I request = some reply)
      (singletonPackets I.n I.m) (singletonAnswers I) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [singletonPackets, singletonAnswers], fun j hj hk => ?_⟩
  simp only [singletonPackets, singletonAnswers, List.get_eq_getElem, List.getElem_ofFn]
  exact valueOracle_reply I _ _

private def singletonScale (I : SMInst) : ℝ := (I.n : ℝ) + I.m + I.B + 1

private theorem singletonScale_pos (I : SMInst) : 1 ≤ singletonScale I := by
  unfold singletonScale
  linarith [Nat.cast_nonneg (α := ℝ) I.n, Nat.cast_nonneg (α := ℝ) I.m,
    Nat.cast_nonneg (α := ℝ) I.B]

private def SingletonCost (f : SMInst → ℝ) : Prop :=
  ∃ C d : ℕ, ∀ I, f I ≤ (C : ℝ) * singletonScale I ^ d

private theorem SingletonCost.mono {f g : SMInst → ℝ}
    (bound : SingletonCost g) (smaller : ∀ I, f I ≤ g I) : SingletonCost f := by
  obtain ⟨C, d, h⟩ := bound
  exact ⟨C, d, fun I => (smaller I).trans (h I)⟩

private theorem SingletonCost.constant (C : ℕ) : SingletonCost (fun _ => (C : ℝ)) :=
  ⟨C, 0, fun _ => by rw [pow_zero, mul_one]⟩

private theorem SingletonCost.add {f g : SMInst → ℝ}
    (first : SingletonCost f) (second : SingletonCost g) :
    SingletonCost fun I => f I + g I := by
  obtain ⟨A, a, hA⟩ := first
  obtain ⟨B, b, hB⟩ := second
  refine ⟨A + B, max a b, fun I => ?_⟩
  have h := singletonScale_pos I
  have left := (hA I).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h (le_max_left a b)) (by positivity : 0 ≤ (A : ℝ)))
  have right := (hB I).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h (le_max_right a b)) (by positivity : 0 ≤ (B : ℝ)))
  push_cast
  linarith only [left, right]

private theorem SingletonCost.pow {f : SMInst → ℝ} (bound : SingletonCost f)
    (nonneg : ∀ I, 0 ≤ f I) (C d : ℕ) : SingletonCost (fun I => (C : ℝ) * f I ^ d) := by
  obtain ⟨A, a, hA⟩ := bound
  refine ⟨C * A ^ d, a * d, fun I => ?_⟩
  calc
    _ ≤ (C : ℝ) * ((A : ℝ) * (singletonScale I) ^ a) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg I) (hA I) _) (by positivity)
    _ = _ := by push_cast; rw [mul_pow, ← pow_mul]; ring

private theorem singletonProductBound (I : SMInst) :
    (I.n : ℝ) * I.m ≤ singletonScale I ^ 2 := by
  unfold singletonScale
  rw [pow_two]
  have hn := Nat.cast_nonneg (α := ℝ) I.n
  have hm := Nat.cast_nonneg (α := ℝ) I.m
  have hB := Nat.cast_nonneg (α := ℝ) I.B
  exact mul_le_mul (by linarith) (by linarith) hm (by positivity)

private theorem singletonCarryCost :
    SingletonCost fun I => (singletonCarry I.n I.m).length := by
  refine ⟨2, 1, fun I => ?_⟩
  have size : (singletonCarry I.n I.m).length = 2*I.n + 2*I.m + 2 := by
    simp [singletonCarry, pack, frame]
    omega
  change ((singletonCarry I.n I.m).length : ℝ) ≤ 2 * singletonScale I ^ 1
  rw [size, pow_one]
  push_cast
  unfold singletonScale
  linarith [Nat.cast_nonneg (α := ℝ) I.B]

private theorem singletonPacketsCost :
    SingletonCost fun I => (pack (singletonPackets I.n I.m)).length := by
  refine ⟨5, 3, fun I => ?_⟩
  have packet : ∀ j : Fin (I.n * I.m), (valuePacket j.divNat {j.modNat}).length ≤
      2*I.n + 2*I.m + 2 := by
    intro j
    have hj : (natBits j.divNat.val).length ≤ I.n := by
      rw [natBits, Nat.size_eq_bits_len, Nat.size_le]
      exact j.divNat.isLt.trans (Nat.lt_two_pow_self)
    simp [valuePacket, pack, frame]
    simp only [Fin.divNat] at hj
    omega
  have cap := SantaClaus.FFE.tab_length packet
  have h : ((pack (singletonPackets I.n I.m)).length : ℝ) ≤
      (I.n : ℝ) * I.m * (2 * (2 * I.n + 2 * I.m + 2) + 1) := by
    exact_mod_cast cap
  have hf : 2 * (2 * (I.n : ℝ) + 2 * I.m + 2) + 1 ≤ 5 * singletonScale I := by
    unfold singletonScale
    linarith [Nat.cast_nonneg (α := ℝ) I.n, Nat.cast_nonneg (α := ℝ) I.m,
      Nat.cast_nonneg (α := ℝ) I.B]
  calc
    _ ≤ _ := h
    _ ≤ singletonScale I ^ 2 * (5 * singletonScale I) := by
      exact mul_le_mul (singletonProductBound I) hf (by positivity)
        (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (singletonScale_pos I)) _)
    _ = _ := by ring

private theorem singletonAnswersCost :
    SingletonCost fun I => (pack (singletonAnswers I)).length := by
  refine ⟨3, 3, fun I => ?_⟩
  have reply : ∀ j : Fin (I.n * I.m), (ratBits (I.v j.divNat {j.modNat})).length ≤ I.B :=
    fun j => I.bits_le j.divNat {j.modNat}
  have cap := SantaClaus.FFE.tab_length reply
  have h : ((pack (singletonAnswers I)).length : ℝ) ≤ (I.n : ℝ) * I.m * (2 * I.B + 1) := by
    exact_mod_cast cap
  have hf : 2 * (I.B : ℝ) + 1 ≤ 3 * singletonScale I := by
    unfold singletonScale
    linarith [Nat.cast_nonneg (α := ℝ) I.n, Nat.cast_nonneg (α := ℝ) I.m,
      Nat.cast_nonneg (α := ℝ) I.B]
  calc
    _ ≤ _ := h
    _ ≤ singletonScale I ^ 2 * (3 * singletonScale I) := by
      exact mul_le_mul (singletonProductBound I) hf (by positivity)
        (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (singletonScale_pos I)) _)
    _ = _ := by ring

private theorem singletonPairCost {f g : SMInst → Word}
    (first : SingletonCost fun I => (f I).length)
    (second : SingletonCost fun I => (g I).length) :
    SingletonCost fun I => (pack [f I, g I]).length := by
  apply ((first.add first).add (second.add second)).add (SingletonCost.constant 2) |>.mono
  intro I
  have h : (pack [f I, g I]).length = 2 * (f I).length + 2 * (g I).length + 2 := by
    simp [pack, frame]
    omega
  rw [h]
  push_cast
  linarith

end SingletonCost


private theorem scanSingletons {output : SMInst → Word}
    (format : ExchangeTree.Writer.W singletonData output) :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ I : SMInst,
      let w := pack [natBits I.n, natBits I.m]
      StageRuns P I w (output I) (I.n * I.m) (wordBudget C d I.n I.m I.B w.length) := by
  obtain ⟨Selector, A, a, select⟩ := singletonStartup
  obtain ⟨Batch, B, b, batch⟩ := queryBatch
  obtain ⟨Retain, R, r, retain⟩ := OracleProgram.retain Batch
  obtain ⟨Post, C, c, post⟩ := singletonPostProgram format
  obtain ⟨Yes, T, t, chosen⟩ := OracleProgram.seq Retain Post
  obtain ⟨P, D, d, branch⟩ := OracleProgram.branch Selector Yes Post
  let carry (I : SMInst) := singletonCarry I.n I.m
  let requests (I : SMInst) := pack (singletonPackets I.n I.m)
  let replies (I : SMInst) := pack (singletonAnswers I)
  let input (I : SMInst) := pack [carry I, requests I]
  let ready (I : SMInst) := 0 < I.n * I.m
  let startTime (I : SMInst) : ℝ := A * ((I.n : ℝ) + I.m + 1) ^ a
  let batchTime (I : SMInst) : ℝ := B * ((requests I).length + (replies I).length + 1 : ℝ) ^ b
  let retainTime (I : SMInst) : ℝ := R * (batchTime I + (carry I).length + (requests I).length + 1) ^ r
  let endTime (I : SMInst) : ℝ := C * ((singletonPostInput I).length + 1 : ℝ) ^ c
  let yesTime (I : SMInst) : ℝ := T * (retainTime I + endTime I + 1) ^ t
  let noTime (I : SMInst) : ℝ := C * ((input I).length + 1 : ℝ) ^ c
  let branchTime (I : SMInst) : ℝ := if ready I then yesTime I else noTime I
  have unit := SingletonCost.constant 1
  have carryCost : SingletonCost (fun I => (carry I).length) := singletonCarryCost
  have requestCost : SingletonCost (fun I => (requests I).length) := singletonPacketsCost
  have replyCost : SingletonCost (fun I => (replies I).length) := singletonAnswersCost
  have initCost : SingletonCost startTime := by
    refine ⟨A, a, fun I => ?_⟩
    unfold startTime singletonScale
    have hB := Nat.cast_nonneg (α := ℝ) I.B
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) a)
      (by positivity)
  have batchCost : SingletonCost batchTime := by
    simpa only [batchTime, Nat.cast_one] using
      ((requestCost.add replyCost).add unit).pow (fun _ => by positivity) B b
  have retainCost : SingletonCost retainTime := by
    simpa only [retainTime, Nat.cast_one] using
      (((batchCost.add carryCost).add requestCost).add unit).pow
        (fun _ => by dsimp [batchTime]; positivity) R r
  have postCost : SingletonCost endTime := by
    simpa only [endTime, Nat.cast_one, singletonPostInput, carry, replies] using
      ((singletonPairCost carryCost replyCost).add unit).pow (fun _ => by positivity) C c
  have yesCost : SingletonCost yesTime := by
    simpa only [yesTime, Nat.cast_one] using ((retainCost.add postCost).add unit).pow
      (fun _ => by dsimp [retainTime, endTime, batchTime]; positivity) T t
  have noCost : SingletonCost noTime := by
    simpa only [noTime, Nat.cast_one] using ((singletonPairCost carryCost requestCost).add unit).pow
      (fun _ => by positivity) C c
  have choiceCost : SingletonCost branchTime := (yesCost.add noCost).mono fun I => by
    unfold branchTime
    split
    · exact le_add_of_nonneg_right (by unfold noTime; positivity)
    · exact le_add_of_nonneg_left (by unfold yesTime retainTime endTime batchTime; positivity)
  have total : SingletonCost (fun I => (D : ℝ) * (startTime I + branchTime I + 1) ^ d) := by
    simpa only [Nat.cast_one] using ((initCost.add choiceCost).add unit).pow (fun I => by
      unfold branchTime
      split <;> (dsimp [startTime, yesTime, retainTime, endTime, batchTime, noTime]; positivity)) D d
  obtain ⟨Z, z, elapsed⟩ := total
  refine ⟨P, Z, z, fun I => ?_⟩
  let header := pack [natBits I.n, natBits I.m]
  have step : OracleRuns (if decide (ready I) then Yes else Post) (valueOracle I) (input I)
      (output I) (I.n * I.m) (branchTime I) := by
    by_cases available : ready I
    · have nonempty : singletonPackets I.n I.m ≠ [] := by
        intro h
        have k := congrArg List.length h
        simp only [singletonPackets, List.length_ofFn, List.length_nil] at k
        exact (Nat.ne_of_gt available) k
      have bRun : OracleRuns Batch (valueOracle I) (requests I) (replies I)
          (I.n * I.m) (batchTime I) := by
        simpa only [requests, replies, batchTime, List.length_ofFn, singletonPackets] using batch (valueOracle I) (singletonPackets I.n I.m)
          (singletonAnswers I) nonempty (singletonPackets_reply I)
      have keep := retain (valueOracle I) (carry I) (requests I) (replies I)
        (I.n * I.m) (batchTime I) bRun
      have run := chosen (valueOracle I) (input I) (singletonPostInput I) (output I)
        (I.n * I.m) 0 (retainTime I) (endTime I) keep (post I)
      simpa only [available, decide_true, ↓reduceIte, branchTime, yesTime, Nat.add_zero] using run
    · have hmProd : I.n * I.m = 0 := Nat.eq_zero_of_not_pos available
      have req : singletonPackets I.n I.m = [] := List.length_eq_zero_iff.mp
        (by simpa only [singletonPackets, List.length_ofFn] using hmProd)
      have rep : singletonAnswers I = [] := List.length_eq_zero_iff.mp
        (by simpa only [singletonAnswers, List.length_ofFn] using hmProd)
      have same : singletonPostInput I = input I := by
        simp only [singletonPostInput, req, rep, input, carry, requests]
      have done := post I
      rw [same] at done
      simpa only [available, decide_false, Bool.false_eq_true, ↓reduceIte,
        branchTime, noTime, hmProd] using done
  have run := branch (valueOracle I) header (input I) (output I) (decide (ready I))
    (I.n * I.m) (startTime I) (branchTime I) (select I.n I.m) step
  refine ⟨I.n * I.m, le_rfl, run.mono ?_⟩
  apply (elapsed I).trans
  unfold wordBudget singletonScale
  have hl := Nat.cast_nonneg (α := ℝ) header.length
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) z)
    (by positivity)

theorem querySingletonTable :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ I : SMInst,
      let w := pack [natBits I.n, natBits I.m]
      StageRuns P I w (singletonData I) (I.n * I.m) (wordBudget C d I.n I.m I.B w.length) :=
  scanSingletons (ExchangeTree.Writer.W.self singletonData)

-- uses: queryBatch, perfectMatchingDecision_fp
theorem bottleneckTrials :
    ∃ (P : OracleProgram) (C d : ℕ), ∀ I : SMInst,
      let w := pack [natBits I.n, natBits I.m]
      StageRuns P I w (pack [ratBits (singletonThreshold I),
        pack ((targetTrials I).map ratBits)]) (I.n * I.m)
        (wordBudget C d I.n I.m I.B w.length) := by
  exact scanSingletons trialScheduleRead

end SantaClaus.Submodular
