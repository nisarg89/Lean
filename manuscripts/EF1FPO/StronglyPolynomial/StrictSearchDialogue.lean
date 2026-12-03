import EF1FPO.StronglyPolynomial.SearchDialogue
import EF1FPO.StronglyPolynomial.StrictOracleDialogue
import EF1FPO.StronglyPolynomial.PrimitiveNames
import EF1FPO.StronglyPolynomial.NativeShortQuery

/-! Represent the executable solver's per-center observations in a pure search
procedure that can replay any threshold. -/

set_option autoImplicit false
namespace EF1FPO.V5StrictRecorder.Dialogue.Search.Strict

open OAI.Optimization.LinearProgramming OracleSpec BitRAM
open V5DecisionSystem (Primitive decisionSystem)
open V5NativeExactReadout (reindex)
open V5SignSearch (State)
open NativePrimitiveNames (strictCount strictIndex strictNames)
open Controller (Batches strictRoots strictReply strict_batches)

def costBound (D k : ℕ) : ℕ := V5ShortScaleRAM.scale D k (V5ShortScaleRAM.gridAt D k)

def integerCosts {D : ℕ} (k : ℕ) (s : State D) : Fin D → ℤ :=
  fun e => ⌊(2 : ℚ)^(V5ShortScaleRAM.gridAt D k) * s.2 e⌋

def sentinel (C : ℕ) : ℚ := -(3*(C:ℚ)+1)

theorem integerCosts_eq {D : ℕ} (k : ℕ) (s : State D) (z : Fin D → ℤ)
    (costs : ∀ e, (2:ℚ)^(V5ShortScaleRAM.gridAt D k) * s.2 e = (z e : ℚ)) :
    integerCosts k s = z := by
  funext e
  simp [integerCosts,costs e]

private theorem recovered_unique {n C : ℕ} {a b : GridNumerator n} {w : Word}
    (ha : V5BoundedNativeTrial.Recovered C a w) (hb : V5BoundedNativeTrial.Recovered C b w) : a = b := by
  obtain ⟨s,x,_,hax,wx⟩ := ha
  obtain ⟨t,y,_,hby,wy⟩ := hb
  have e : V5BoundedNativeTrial.requestWord (0,s,x) = V5BoundedNativeTrial.requestWord (0,t,y) := by
    simpa only [V5BoundedNativeTrial.requestWord,dyadicQuery,List.append_assoc] using
      congrArg (encodeUnary 0 ++ ·) (wx.symm.trans wy)
  have he := V5BoundedNativeTrial.requestWord_injective n e
  cases Prod.mk.inj he |>.2
  exact hax.symm.trans hby

noncomputable def readPoint (n C : ℕ) (w : Word) : GridNumerator n := by
  classical
  exact if h : ∃ y : GridNumerator n, V5BoundedNativeTrial.Recovered C y w then h.choose else 0

theorem readPoint_eq {n C : ℕ} (w : Word) (y : GridNumerator n)
    (hy : V5BoundedNativeTrial.Recovered C y w) : readPoint n C w = y := by
  classical
  let h : ∃ z : GridNumerator n, V5BoundedNativeTrial.Recovered C z w := ⟨y,hy⟩
  simp only [readPoint,dite_eq_left h]
  exact recovered_unique h.choose_spec hy

noncomputable def bats {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I} (hd : d.Matches f)
    (C : ℕ) (c : Primitive I → ℤ) : Batches :=
  if h : sentinel C ≤ (c .floor : ℚ) then
    (strict_batches d f C (V5TrialDriver.biasBits I.n C) c (sentinel C) hd h).choose
  else ⟨fun _ => [],fun _ _ => []⟩

theorem bats_roots {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (C : ℕ) (c : Primitive I → ℤ) (floor : sentinel C ≤ (c .floor : ℚ))
    (w : V5BoundedNativeTrial.Request I.n) :
    (bats hd C c).roots (V5BoundedNativeTrial.requestWord w) = strictRoots d C c (sentinel C) w := by
  simp only [bats,dite_eq_left floor]
  exact (strict_batches d f C _ c _ hd floor).choose_spec.1 w

theorem bats_oracle {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (C : ℕ) (c : Primitive I → ℤ) (q : ℚ) (hq : 0<q)
    (floor : sentinel C ≤ (c .floor : ℚ)) :
    (bats hd C c).oracle (probe q) =
      V5BoundedNativeTrial.oracle (strictReply f C (V5TrialDriver.biasBits I.n C) c q) := by
  simp only [bats,dite_eq_left floor]
  exact (strict_batches d f C _ c _ hd floor).choose_spec.2.1 q hq

theorem bats_length {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (C : ℕ) (c : Primitive I → ℤ) (w : Word) :
    ((bats hd C c).roots w).length ≤ I.n*I.m := by
  unfold bats
  split
  · rename_i floor
    exact (strict_batches d f C _ c _ hd floor).choose_spec.2.2 w
  · simp

noncomputable def center {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (r : Fin (strictCount I) → ℚ)
    (R : V5NativeShortQuery.Roster I.n (strictCount I)) (answer : V5Exact.Paths I.n (strictCount I) → Bool)
    (p : BitProgram) (k : ℕ) (s : State (strictCount I)) : Search.Center p (strictCount I) Bool :=
  let C := costBound (strictCount I) k
  let z := integerCosts k s
  ⟨bats hd C (fun e => z (strictIndex e)),
   p.initial (contractionInput I.n (V5TrialDriver.biasBits I.n C) (V5TrialDriver.outputBits C)),
   fun out =>
     let y := readPoint I.n C out.bufferRev.reverse
     let paths := (V5TightPaths.packet R z y).1
     match V5NativeShortQuery.first r s.2 paths with
     | none => .inl (answer paths)
     | some cut => .inr cut⟩

theorem floor_of_bound {I : Instance} (C : ℕ) (z : Fin (strictCount I) → ℤ)
    (bound : ∀ e, |(z e : ℝ)| ≤ C) :
    sentinel C ≤ (z (strictIndex (.floor : Primitive I)) : ℚ) := by
  have h := (abs_le.mp (bound (strictIndex (.floor : Primitive I)))).1
  have le : -(C:ℚ) ≤ (z (strictIndex (.floor : Primitive I)) : ℚ) := by exact_mod_cast h
  apply le_trans _ le
  have nonneg : 0 ≤ (C:ℚ) := by positivity
  linarith [show sentinel C = -(3*(C:ℚ)+1) from rfl]

theorem oracle_reindex {I : Instance} (f : V5Localize.Factors I) (q : ℚ) (C b : ℕ)
    (z : Fin (strictCount I) → ℤ) :
    strictReply f C b (fun e => z (strictIndex e)) q =
      V5BoundedNativeTrial.replyGrid (V5TrialDriver.biased
        (V5NativeShortPoint.realMap (reindex (strictNames I) (decisionSystem f (q : ℝ))) z) C b) := by
  have eval : V5NativeShortPoint.realMap (decisionSystem f (q : ℝ)) (fun e => z (strictIndex e)) =
      V5NativeShortPoint.realMap (reindex (strictNames I) (decisionSystem f (q : ℝ))) z := by
    funext x i
    symm
    exact NativePrimitiveNames.reindex_eval_at (strictNames I) (decisionSystem f (q : ℝ))
      (fun e => (z e : ℝ)) (fun e => (z (strictIndex e) : ℝ)) (fun _ => rfl) x i
  simp only [strictReply,eval]

theorem finish_at {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (r : Fin (strictCount I) → ℚ)
    (R : V5NativeShortQuery.Roster I.n (strictCount I)) (answer : V5Exact.Paths I.n (strictCount I) → Bool)
    (p : BitProgram) (k : ℕ) (s : State (strictCount I)) (z : Fin (strictCount I) → ℤ)
    (out : p.Config) (y : GridNumerator I.n)
    (scale : ∀ e, (2:ℚ)^(V5ShortScaleRAM.gridAt (strictCount I) k) * s.2 e = (z e : ℚ))
    (output : V5BoundedNativeTrial.Recovered (costBound (strictCount I) k) y out.bufferRev.reverse)
    (G : V5NativeShortQuery.System I.n (strictCount I))
    (greatest : V5TrialDriver.Greatest (V5NativeShortPoint.realMap G z) y)
    (short : V5ExactSearch.ShortCenter (V5NativeShortQuery.capM I.n) s.2) :
    (center hd r R answer p k s).finish out =
      (V5ExactSearch.query r (V5NativeShortQuery.source G R) s.2).map
        (fun payload => answer payload.paths) id := by
  unfold center
  dsimp only
  rw [integerCosts_eq k s z scale,readPoint_eq _ y output]
  rw [V5NativeShortQuery.paths_scaled G R s.2 z y _ scale greatest,
    V5NativeShortQuery.query_first r s.2 G R short]
  cases V5NativeShortQuery.first r s.2 (V5NativeShortQuery.paths G R s.2) <;> rfl

theorem visit {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (r : Fin (strictCount I) → ℚ)
    (R : V5NativeShortQuery.Roster I.n (strictCount I)) (answer : V5Exact.Paths I.n (strictCount I) → Bool)
    (p : BitProgram) (q : ℚ) (hq : 0<q) (k : ℕ) (s : State (strictCount I))
    (z : Fin (strictCount I) → ℤ) (elapsed : ℕ) (last : p.Config)
    (scale : ∀ e, (2:ℚ)^(V5ShortScaleRAM.gridAt (strictCount I) k) * s.2 e = (z e : ℚ))
    (bound : ∀ e, |(z e : ℝ)| ≤ costBound (strictCount I) k)
    (run : let C := costBound (strictCount I) k
      let b := V5TrialDriver.biasBits I.n C
      let prec := V5TrialDriver.outputBits C
      let G := reindex (strictNames I) (decisionSystem f (q : ℝ))
      let reply := V5BoundedNativeTrial.replyGrid (V5TrialDriver.biased
        (V5NativeShortPoint.realMap G z) C b)
      p.Run (V5BoundedNativeTrial.oracle reply) (p.initial (contractionInput I.n b prec)) elapsed last)
    (halt : last.pc = none) :
    Search.Visit p (center hd r R answer p) (probe q) k s elapsed last last.transcript.reverse := by
  let C := costBound (strictCount I) k
  have floor := floor_of_bound (I := I) C z bound
  have c := integerCosts_eq k s z scale
  refine ⟨?_,halt,by simp [center,BitProgram.initial]⟩
  change p.Run ((bats hd C (fun e => integerCosts k s (strictIndex e))).oracle (probe q)) _ elapsed last
  rw [c,bats_oracle hd C _ q hq floor,oracle_reindex]
  exact run

theorem chronology_of_runs {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (hd : d.Matches f) (r : Fin (strictCount I) → ℚ)
    (R : V5NativeShortQuery.Roster I.n (strictCount I)) (answer : V5Exact.Paths I.n (strictCount I) → Bool)
    (p : BitProgram) (B rounds D H : ℕ) (hist : ℚ → List (ℚ × Bool)) (verdict : ℚ → Bool)
    (depth : ((I.n*I.m+2)*B+2)*rounds+1 ≤ D)
    (realized : ∀ q, 0<q → ∃ calls ≤ rounds,
      Search.Run p (center hd r R answer p) (probe q) B (verdict q) 0 (1,0) calls (hist q))
    (height : ∀ q, 0<q → ∀ a e, (a,e) ∈ hist q → 0<a ∧ V5RamSize.Height H a) :
    Chronology hist verdict D H := by
  let world := center hd r R answer p
  let start : Search.control (D:=strictCount I) (R:=Bool) p := .outer (.inl (0,1,0))
  have limited (k) (s : State (strictCount I)) (w : Word) :
      ((world k s).batches.roots w).length ≤ I.n*I.m :=
    bats_length hd _ _ w
  have evaluated (q : ℚ) (hq : 0<q) :
      (Dialogue.run (Search.flow p world) (probe q) D start).answers = hist q ∧
      (Dialogue.run (Search.flow p world) (probe q) D start).result = some (verdict q) := by
    obtain ⟨calls,le,trace⟩ := realized q hq
    obtain ⟨fuel,clock,events,res⟩ := Search.follows p world (probe q) B (I.n*I.m) (verdict q)
      limited 0 (1,0) calls (hist q) trace
    have close : fuel≤D := clock.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ le) 1).trans depth)
    obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le close
    have all := Nested.add_fuel (Search.flow p world) (probe q) fuel extra start (verdict q) res
    rw [e,all]
    exact ⟨events,res⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq
    rw [← (evaluated q hq).1]
    exact Dialogue.length _ _ _ _
  · intro q hq a e mem
    obtain ⟨pos,h⟩ := height q hq a e mem
    have obs := Dialogue.compared (Search.flow p world) (probe q) D start a e ((evaluated q hq).1.symm ▸ mem)
    exact ⟨pos,h,obs⟩
  · intro q q' hq hq' k pre
    rw [← (evaluated q hq).1, ← (evaluated q' hq').1] at pre ⊢
    exact Dialogue.next_root (Search.flow p world) (probe q) (probe q') D start k pre
  · intro q q' hq hq' same
    rw [← (evaluated q hq).1, ← (evaluated q' hq').1] at same
    exact Option.some.inj ((evaluated q hq).2.symm.trans
      ((Dialogue.terminal (Search.flow p world) (probe q) (probe q') D start same).trans (evaluated q' hq').2))

end EF1FPO.V5StrictRecorder.Dialogue.Search.Strict
