import EF1FPO.StronglyPolynomial.StrictEntry
import EF1FPO.StronglyPolynomial.GridClock
import EF1FPO.StronglyPolynomial.GeometryArena
import EF1FPO.StronglyPolynomial.TrialReplayBounds

/-! Dimension-only machine bounds needed by a native strict call. Work uses
only the ambient dimensions, and width also accounts for the input rationals. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictBudget
open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open RuntimeWorkspace (dimension limitCap factorBase)
open V5NativeShortQuery (capM budget)
open V5NativeSearchSetup (Mem)
open V5EllipsoidNativeSearch (horizon)

noncomputable def A : ℕ := ExactController.coefficient
noncomputable def d : ℕ := ExactController.degree
def capTime (D n : ℕ) : ℕ := 12*limitCap D n+120
def Hfactor (J : Instance) (vBits : ℕ) := StrictFactorWidth.heightBound J.n vBits
noncomputable def Hgate (X vBits : ℕ) := 2*StrictCall.rootHeight.eval (X+vBits+1)+2+vBits

noncomputable def roundClock (n D X point : ℕ) : ℕ :=
  2+((TrialPreparation.clockPolynomial A d).eval X+
    (point+(((ReplayRewire.clock D n+3)+V5TightPathsRAM.Reader.cost n D)+
      (V5ReplayRosterRAM.cost n D (V5ReplayPairRAM.cost D (capM n))+
        (capTime D n+3)))))

structure Limits (J : Instance) (C e N M X vBits W Y T B : ℕ)
    (s : Mem) where
  work : let b := RAM.polyBound C e (N+M)
    J.n ≤ Y ∧ J.m ≤ Y ∧ s.index 46 ≤ Y ∧ s.index 11 ≤ Y ∧
      s.index 13 ≤ Y ∧ s.index 45 ≤ Y ∧ b ≤ Y
  inner : ℕ
  innerBound : TrialBudget.Bound (dimension false J.n J.m) J.n inner A d
  innerSpace : 4*inner+3 ≤ RAM.polyBound C e (N+M)
  prepares : SolverResidence.TrialBudget (dimension false J.n J.m) J.n (RAM.polyBound C e (N+M)) A d W
  history : inner ≤ B
  actualRoot : vBits+(vBits*(J.m+1)+J.m) ≤ StrictCall.rootHeight.eval (X+vBits+1)
  quotaWidth : V5NativeSearchSetup.quotaWidth (dimension false J.n J.m) (capM J.n) ≤ W
  matrixWidth : V5EllipsoidNativeSearch.widthCap (dimension false J.n J.m) (capM J.n) ≤ W
  factorWidth : 3+2*Hfactor J vBits ≤ W
  storageWidth : V5ShortTrialEnvelope.budget (RAM.polyBound C e (N+M)) ≤ W
  normWidth : 6*RAM.polyBound C e (N+M)+7 ≤ W
  pairWidth : ∀ k < horizon (dimension false J.n J.m) (capM J.n),
    V5ReplayPairRAM.TrialReplay.pairWidth J.n (dimension false J.n J.m) k (Hfactor J vBits) ≤ W
  productWidth : V5ExactPathProductsRAM.width (3+2*Hfactor J vBits) J.n ≤ W
  squareWidth : 3+2*(2*(Hfactor J vBits*J.n)) ≤ W
  gateWidth : V5CutoffRAM.width (3+2*(Hgate X vBits+Hgate X vBits)) J.m 1 ≤ W
  recordedWidth : 3+2*(Hgate X vBits+(Hgate X vBits*(J.m+1)+J.m)) ≤ W
  point : ℕ
  pointTime : ∀ k < horizon (dimension false J.n J.m) (capM J.n),
    let D := dimension false J.n J.m
    V5NativeShortPoint.integerClock ExactController.program (StrictTrialRows.clock J (RAM.polyBound C e (N+M)))
      D k (V5ShortScaleRAM.gridAt D k) J.n (budget A d J.n D k) ≤ point
  clock : let D := dimension false J.n J.m
    StrictEntry.clock C e J.n J.m N M Y +
      V5EllipsoidNativeSearch.cost D (capM J.n) (roundClock J.n D (RAM.polyBound C e (N+M)) point) +
      RAM.polyBound 26 2 (J.n+D) + (4*J.n+88) ≤ T

open Polynomial

local macro "eval_nat_poly" : tactic =>
  `(tactic| simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_comp])

private noncomputable def monomialClock (c e : ℕ) : Polynomial ℕ :=
  C c*(X+1)^e

private theorem eval_monomialClock (c e x : ℕ) : (monomialClock c e).eval x=RAM.polyBound c e x := by
  unfold monomialClock RAM.polyBound
  eval_nat_poly

private noncomputable def quota : Polynomial ℕ :=
  let h := 3*X+1
  3+2*(5+X+h*h+h*(h+2*(X+1)+1)+(X+1))

private theorem quota_le (D M B : ℕ) (hD : D ≤ B) (hM : M ≤ B) :
    V5NativeSearchSetup.quotaWidth D M ≤ quota.eval B := by
  unfold V5NativeSearchSetup.quotaWidth V5NativeSearchSetup.expCap V5EllipsoidSqrtBounds.budgetExponent quota
  dsimp only
  eval_nat_poly
  gcongr

private theorem limit_le (D M B : ℕ) (hD : D ≤ B) (hM : M ≤ B) :
    V5EllipsoidNativeSearch.limit D M ≤ V5EllipsoidNativeSearch.horizonPolynomial.eval B := by
  unfold V5EllipsoidNativeSearch.limit V5EllipsoidSqrtBounds.stepLimit
    V5EllipsoidSqrtBounds.budgetExponent V5EllipsoidNativeSearch.horizonPolynomial
  dsimp only
  eval_nat_poly
  gcongr

private noncomputable def row : Polynomial ℕ :=
  let cut := 25+X*(24+(6+20*X)+1)
  let level := 7+X*(13+35*X)+cut
  let dense := 30+X*(X*(4*X+20)+6*X+60)+20*X+(6+X*(X*(32+9*X)+16))
  let cell := dense+(32+4*X)+(level+10*X+7)
  13*X+10+X*(cell+4+292*X+48)

private theorem row_le (J : Instance) (N : ℕ) (n : J.n ≤ N) (m : J.m ≤ N) :
    StrictTrialRows.clock J N ≤ row.eval N := by
  unfold StrictTrialRows.clock ShortRows.clock StrictCell.clock DenseRowSetup.clock RivalRecords.count
    StrictEvaluator.clock V5RivalLevelsRAM.cost V5RivalLevelsRAM.prepareCost V5CutoffRAM.cost
    V5CutoffRAM.scanCost V5CutoffRAM.productCost row
  eval_nat_poly
  simp only [ite_true,Nat.mul_zero,Nat.add_zero]
  norm_num
  have term : J.m*20 ≤ 20*N := by rw [Nat.mul_comm 20 N]; exact Nat.mul_le_mul_right 20 m
  gcongr

private noncomputable def load : Polynomial ℕ :=
  (5+X*(8*X+7))+(16*X+20)+4+(5+X*(X*(X*24+6)+7))

private theorem load_le (n m B : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    FactorLoader.strictClock n m ≤ load.eval B := by
  unfold FactorLoader.strictClock ValuationScale.clock V5GridGainsRAM.costAt
    V5GridGainsRAM.rowCostAt V5GridGainsRAM.rivalCostAt V5GridGainsRAM.entryCostAt
    V5GridLevelsRAM.powCost load
  eval_nat_poly
  simp only [Nat.add_assoc]
  norm_num
  gcongr

private noncomputable def trialClock : Polynomial ℕ :=
  2+(TrialPreparation.clockPolynomial A d+TrialBudget.pointClock ExactController.program row+
    GridClock.extract+GridClock.roster (GridClock.roster (46*X+51))+(12*X+123))

private theorem round_le (n D S : ℕ) (hn : n ≤ S) (hd : D ≤ S) (hK : capM n ≤ S)
    (space : limitCap D n ≤ S) :
    roundClock n D S ((TrialBudget.pointClock ExactController.program row).eval S) ≤ trialClock.eval S := by
  have extract := GridClock.extraction_le n D S hn hd
  have replay := GridClock.replay_le n D S hn hd hK
  have pack : capTime D n+3 ≤ 12*S+123 := by
    unfold capTime
    omega
  unfold roundClock trialClock
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat,Polynomial.eval_mul,Polynomial.eval_X]
  omega

private noncomputable def factorSize : Polynomial ℕ := (2*X+1)*(2*X)+4*X+2

private theorem factor_le (n v z : ℕ) (hn : n ≤ z) (hv : v ≤ z) :
    StrictFactorWidth.heightBound n v ≤ factorSize.eval z := by
  simp only [factorSize,StrictFactorWidth.heightBound,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  gcongr

private noncomputable def gateSize : Polynomial ℕ := 2*StrictCall.rootHeight+2+X

private noncomputable def width (work : Polynomial ℕ) : Polynomial ℕ :=
  let h := factorSize
  let g := gateSize
  let w := 3+2*(g+g)
  let pair := (3+2*((work+1)*work))+(3+2*(h*work))+(3+2*work)
  quota.comp work + V5EllipsoidNativeSearch.widthPolynomial.comp work + (3+2*h) +
    C (2^32) * work^7 + (6*work+7) + pair + (3+2*((3+2*h)*X)) +
    (3+2*(2*(h*X))) + (3+2*(w+(w*(X+1)+X)*2)) + (3+2*(g+(g*(X+1)+X)))

private noncomputable def entryClock (c e : ℕ) (work y : Polynomial ℕ) : Polynomial ℕ :=
  1+((V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts c e)+(RuntimeWorkspace.clock false).comp y)+
    78+load.comp work+
      (V5NativeSearchSetup.timePolynomial.comp (3*work)+9*(V5EllipsoidNativeSearch.horizonPolynomial.comp work)+18)+4

private noncomputable def totalClock (c e : ℕ) (work y : Polynomial ℕ) : Polynomial ℕ :=
  entryClock c e work y + (V5EllipsoidNativeSearch.totalPolynomial trialClock).comp work +
    26*(2*work+1)^2 + (4*work+88)

theorem exists_limits (arenaC arenaE : ℕ) :
    ∃ (C e : ℕ) (Yp T Wd B : Polynomial ℕ),
      (∀ x n m : ℕ, n+m ≤ 2*(x+1) → TrialBudget.Bound (dimension false n m) n (B.eval x) A d) ∧
      ∀ (J : Instance) (N M X vBits W cap : ℕ) (s : Mem),
        J.n=N → J.m ≤ N+M → N+M ≤ X  → 
        max cap (factorBase (s.index 46) J.n) ≤ RAM.polyBound arenaC arenaE X  → 
        s.index 11 ≤ s.index 46 → s.index 13 ≤ s.index 46 → s.index 45 ≤ s.index 46  → 
        Wd.eval (X+vBits+1) ≤ W  → 
        Nonempty (Limits J C e N M X vBits W (Yp.eval X) (T.eval X) (B.eval X) s) := by
  let large := TrialBudget.envelope A d + GeometryArena.reserved.comp TrialBudget.dimensions
  obtain ⟨c0,e,room⟩ := EndpointPass.Ambient.polynomial_twice large
  let c := 4*c0+3
  let B := monomialClock c0 e
  let Work := monomialClock c e
  let Yp := Work + monomialClock arenaC arenaE
  have needed (x : ℕ) : large.eval (2*(x+1)) ≤ B.eval x := (eval_monomialClock c0 e x).symm ▸ room x
  have bound (x n m : ℕ) (h : n+m ≤ 2*(x+1)) : TrialBudget.Bound (dimension false n m) n (B.eval x) A d := by
    apply TrialBudget.bound false n m A d
    refine ((TrialBudget.monotone (TrialBudget.envelope A d)) h).trans ?_
    have more := needed x
    simp only [large,Polynomial.eval_add] at more
    exact (Nat.le_add_right _ _).trans more
  refine ⟨c,e,Yp,totalClock c e Work Yp,width Work,B,bound,?_⟩
  intro J N M x v W cap s hn hm hx addr hv hr hw wide
  let x0 := N+M
  let Z := x+v+1
  let b := RAM.polyBound c e x0
  let b' := Work.eval x
  let z' := Work.eval Z
  let inner := B.eval x0
  let D := dimension false J.n J.m
  let K := capM J.n
  let Y := Yp.eval x
  let Hf := Hfactor J v
  let Hg := Hgate x v
  let H := factorSize.eval Z
  let R := gateSize.eval Z
  have both : J.n+J.m ≤ 2*(x0+1) := by
    change J.n+J.m ≤ 2*(N+M+1)
    omega
  have innerBound : TrialBudget.Bound D J.n inner A d := bound x0 J.n J.m both
  have innerSpace : 4*inner+3 ≤ b := by
    have powRoom : 1 ≤ (x0+1)^e := Nat.one_le_pow _ _ (by omega)
    have three := Nat.mul_le_mul_left 3 powRoom
    simp only [inner,B,eval_monomialClock,b,c,RAM.polyBound,Nat.add_mul,Nat.mul_assoc]
    omega
  have innerLe : inner ≤ b := by omega
  have history : inner ≤ B.eval x := (TrialBudget.monotone B) hx
  have trial : TrialBudget.Bound D J.n b A d := by
    apply TrialBudget.bound false J.n J.m A d
    have lower := (TrialBudget.monotone (TrialBudget.envelope A d)) both
    have big := needed x0
    simp only [large,Polynomial.eval_add] at big
    exact lower.trans ((Nat.le_add_right _ _).trans (big.trans innerLe))
  have fit : b ≤ RAM.polyBound c e x := V5RamSize.polyBound_mono_input hx
  have fit' : b ≤ b' := by simpa only [b',Work,eval_monomialClock] using fit
  have xZ : x ≤ Z := by
    change x ≤ x+v+1
    omega
  have fitZ : b' ≤ z' := (TrialBudget.monotone Work) xZ
  have grow : b ≤ z' := fit'.trans fitZ
  obtain ⟨dLen,nLen,kLen⟩ := TrialBudget.dimensions_le false J.n J.m
  let sz := TrialBudget.dimensions.eval (2*(x0+1))
  have hd : D ≤ sz := dLen.trans ((TrialBudget.monotone TrialBudget.dimensions) both)
  have hM : K ≤ sz := kLen.trans ((TrialBudget.monotone TrialBudget.dimensions) both)
  have hN : J.n ≤ sz := nLen.trans ((TrialBudget.monotone TrialBudget.dimensions) both)
  have arena : limitCap D J.n ≤ b := by
    have cap := GeometryArena.cap_lt D K J.n (V5EllipsoidNativeSearch.limit D K) sz hd hM hN le_rfl
    apply cap.le.trans
    have more := needed x0
    simp only [large,Polynomial.eval_add,Polynomial.eval_comp] at more
    exact (Nat.le_add_left _ _).trans (more.trans innerLe)
  have dB : D ≤ b := trial.dim
  have nB : J.n ≤ b := trial.agents
  have kB : K ≤ b := trial.normal
  have mB : J.m ≤ b := by
    have all : J.m ≤ J.n*J.n*J.m := Nat.le_mul_of_pos_left _ (Nat.mul_pos J.hn J.hn)
    have inside : J.n*J.n*J.m ≤ D := by
      unfold D dimension RuntimeWorkspace.levelCount
      simp
    exact all.trans (inside.trans dB)
  have nZ : J.n ≤ Z := by dsimp [Z]; omega
  have mZ : J.m ≤ Z := by dsimp [Z]; omega
  have vZ : v ≤ Z := by dsimp [Z]; omega
  have small : Hf ≤ H := factor_le J.n v Z nZ vZ
  have root : Hg ≤ R := by
    have evalR : R = 2*StrictCall.rootHeight.eval Z+2+Z := by
      simp only [R,gateSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    rw [evalR]
    exact Nat.add_le_add_left vZ (2*StrictCall.rootHeight.eval Z+2)
  have widthAt : quota.eval z'+V5EllipsoidNativeSearch.widthPolynomial.eval z'+(3+2*H)+
      2^32*z'^7+(6*z'+7)+((3+2*((z'+1)*z'))+(3+2*(H*z'))+(3+2*z'))+
      (3+2*((3+2*H)*Z))+(3+2*(2*(H*Z)))+
      (3+2*((3+2*(R+R))+((3+2*(R+R))*(Z+1)+Z)*2))+(3+2*(R+(R*(Z+1)+Z))) ≤ W := by
    simpa only [width,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_comp] using wide
  have work : J.n ≤ Y ∧ J.m ≤ Y ∧ s.index 46 ≤ Y ∧ s.index 11 ≤ Y ∧ s.index 13 ≤ Y ∧ s.index 45 ≤ Y ∧ b ≤ Y := by
    have baseL : factorBase (s.index 46) J.n ≤ RAM.polyBound arenaC arenaE x := (le_max_right _ _).trans addr
    have baseH : s.index 46 ≤ RAM.polyBound arenaC arenaE x :=
      (show s.index 46 ≤ factorBase (s.index 46) J.n by unfold factorBase; omega).trans baseL
    have eq : Y=b'+RAM.polyBound arenaC arenaE x := by
      simp only [Y,Yp,b',Polynomial.eval_add,eval_monomialClock]
    have memory : RAM.polyBound arenaC arenaE x ≤ Y := eq.symm ▸ Nat.le_add_left _ _
    have clocks : b ≤ Y := fit'.trans (eq.symm ▸ Nat.le_add_right _ _)
    have ptrBound := baseH.trans memory
    exact ⟨nB.trans clocks,mB.trans clocks,ptrBound,hv.trans ptrBound,hr.trans ptrBound,hw.trans ptrBound,clocks⟩
  have quotaBound : V5NativeSearchSetup.quotaWidth D K ≤ W :=
    (quota_le D K z' (dB.trans grow) (kB.trans grow)).trans (by omega)
  have loopBound := V5EllipsoidNativeSearch.dimension_bounds D K z' 0 0 (dB.trans grow)
    (kB.trans grow) (by simp) (V5ShortTrialEnvelope.sign_horizon D K)
  have matrixBound : V5EllipsoidNativeSearch.widthCap D K ≤ W := loopBound.2.trans (by omega)
  have factorBound : 3+2*Hf ≤ W := by omega
  have storageBound : V5ShortTrialEnvelope.budget b ≤ W := by
    unfold V5ShortTrialEnvelope.budget
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _)).trans (by omega)
  have normBound : 6*b+7 ≤ W := by omega
  have pairBound (k : ℕ) (hk : k<horizon D K) : V5ReplayPairRAM.TrialReplay.pairWidth J.n D k Hf ≤ W := by
    have short : V5ShortScaleRAM.height D k ≤ z' := (trial.round k hk).2.2.1.trans grow
    have room : K ≤ z' := kB.trans grow
    have cut : (V5ShortScaleRAM.height D k+1)*K ≤ (z'+1)*z' :=
      Nat.mul_le_mul (by omega) room
    have fac : Hf*K ≤ H*z' := Nat.mul_le_mul small room
    change max (3+2*((V5ShortScaleRAM.height D k+1)*K)) (max (3+2*(Hf*K)) (3+2*K)) ≤ W
    exact max_le (by omega) (max_le (by omega) (by omega))
  have productBound : V5ExactPathProductsRAM.width (3+2*Hf) J.n ≤ W := by
    have mult : (3+2*Hf)*J.n ≤ (3+2*H)*Z := Nat.mul_le_mul (by omega) nZ
    unfold V5ExactPathProductsRAM.width
    omega
  have squareBound : 3+2*(2*(Hf*J.n)) ≤ W := by
    have mult := Nat.mul_le_mul small nZ
    omega
  have gateBound : V5CutoffRAM.width (3+2*(Hg+Hg)) J.m 1 ≤ W := by
    have product : (3+2*(Hg+Hg))*(J.m+1) ≤ (3+2*(R+R))*(Z+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold V5CutoffRAM.width
    omega
  have recordBound : 3+2*(Hg+(Hg*(J.m+1)+J.m)) ≤ W := by
    have product : Hg*(J.m+1) ≤ R*(Z+1) := Nat.mul_le_mul root (by omega)
    omega
  let point := (TrialBudget.pointClock ExactController.program row).eval b
  have pointTime (k : ℕ) (hk : k < horizon D K) :
      V5NativeShortPoint.integerClock ExactController.program (StrictTrialRows.clock J b) D k
        (V5ShortScaleRAM.gridAt D k) J.n (budget A d J.n D k) ≤ point :=
    TrialBudget.integer_clock ExactController.program row (StrictTrialRows.clock J b) D J.n
      b A d k trial J.hn hk (row_le J b nB mB)
  let trialT := roundClock J.n D b point
  have callbackLe : trialT ≤ trialClock.eval b' :=
    (round_le J.n D b nB dB kB arena).trans ((TrialBudget.monotone trialClock) fit')
  have timeBounds := V5EllipsoidNativeSearch.dimension_bounds D K b' trialT trialClock
    (dB.trans fit') (kB.trans fit') callbackLe (V5ShortTrialEnvelope.sign_horizon D K)
  have entryLe : StrictEntry.clock c e J.n J.m N M Y ≤ (entryClock c e Work Yp).eval x := by
    have setup : (V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts c e).eval (N+M)  ≤ 
        (V5ParametricBudgetRAM.setupPoly SolverAllocation.budgetPorts c e).eval x :=
      (TrialBudget.monotone _) hx
    have packet : D+K+J.n ≤ 3*b' := by omega
    have setupSearch : V5NativeSearchSetup.timePolynomial.eval (D+K+J.n)  ≤ 
        V5NativeSearchSetup.timePolynomial.eval (3*b') := (TrialBudget.monotone _) packet
    have loadLe := load_le J.n J.m b' (nB.trans fit') (mB.trans fit')
    have kTime := limit_le D K b' (dB.trans fit') (kB.trans fit')
    unfold entryClock StrictEntry.clock
    simp only [Polynomial.eval_add, Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_one]
    change 1+(_+(RuntimeWorkspace.clock false).eval Y)+78+FactorLoader.strictClock J.n J.m+
      (V5NativeSearchSetup.timePolynomial.eval (D+K+J.n)+9*V5EllipsoidNativeSearch.limit D K+18)+4 ≤ _
    change _ ≤ 1+(_+(RuntimeWorkspace.clock false).eval Y)+78+load.eval b'+
      (V5NativeSearchSetup.timePolynomial.eval (3*b')+9*V5EllipsoidNativeSearch.horizonPolynomial.eval b'+18)+4
    omega
  have time : StrictEntry.clock c e J.n J.m N M Y + V5EllipsoidNativeSearch.cost D K trialT +
      RAM.polyBound 26 2 (J.n+D) + (4*J.n+88) ≤ (totalClock c e Work Yp).eval x := by
    have args : J.n+D+1 ≤ 2*b'+1 := by omega
    have products : RAM.polyBound 26 2 (J.n+D) ≤ 26*(2*b'+1)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left args _)
    unfold totalClock
    simp only [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one]
    change _ ≤ (entryClock c e Work Yp).eval x+(V5EllipsoidNativeSearch.totalPolynomial trialClock).eval b'+
      26*(2*b'+1)^2+(4*b'+88)
    omega
  have prep := TrialBudget.actual false J.n J.m b A d W trial normBound
  have actualRoot := StrictCall.rootHeight_bound x J.m v v v (hm.trans hx) le_rfl le_rfl
  exact ⟨⟨work,inner,innerBound,innerSpace,prep,history,actualRoot,quotaBound,matrixBound,factorBound,
    storageBound,normBound,pairBound,productBound,squareBound,gateBound,recordBound,point,pointTime,time⟩⟩

end EF1FPO.StronglyPolynomial.StrictBudget
