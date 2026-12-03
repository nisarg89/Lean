import EF1FPO.StronglyPolynomial.EndpointPass

/-! The ordinal clock is charged against the original, uncompressed input
dimensions, including when preparation discards zero columns. -/

set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.EndpointPass.Ambient

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate (Invariant Mask working)
open V5ParametricBracketRAM (Safe)
open V5CeilingPassRAM (EndpointSpec Stable staysIndex)

variable {I : Instance} {mode : Bool}

def budgetPorts : V5ParametricBudgetRAM.Ports 512 := ⟨41,42,502⟩

def fragment (oracle : Fragment) (C e : ℕ) : Fragment :=
  (Fragment.ofBlock backupHeader).seq
    ((V5ParametricBudgetRAM.fragment budgetPorts C e).seq (finish oracle))

noncomputable def time (C e : ℕ) : Polynomial ℕ :=
  let D := V5ParametricBudgetRAM.ordinalPoly C e
  V5ParametricBudgetRAM.setupPoly budgetPorts C e + Polynomial.C 11 +
    Polynomial.X * (D * (Polynomial.C 2 * D + Polynomial.C 40) + Polynomial.C 29)

def Supplier (P : Preparation I mode) (D A : Set ℕ) (R : Mem → Prop)
    (W C e : ℕ) (oracle : Fragment) (endpoints : V5CeilingStep.Endpoints) : Prop :=
  (∀ j, staysIndex A j → j < 512 ∧ j ≠ 502 ∧ j ≠ StrictCallFrame.backupPointer ∧ j ≠ 488) ∧
  (∀ m, R m → m.index 41 = I.n ∧ m.index 42 = I.m) ∧
  ∀ s w m u t, Invariant P s w → R m → Safe W m → m.data 7 = 0 →
    let J := working P.prepared s
    let f := V5ForestBuild.factors J
    V5ImbalanceRAM.Input f m → m.data 6 = f.phi →
    BackupAt J.n m u → V5ParametricBudgetRAM.Ready budgetPorts C e I.n I.m u t →
    Nonempty (Supply P s t D A W (V5ParametricBudgetRAM.D0 C e I.n I.m) oracle endpoints)

instance fragment_fixedAccess (oracle : Fragment) [oracle.FixedAccess] (C e : ℕ) :
    (fragment oracle C e).FixedAccess := by
  unfold fragment
  letI := V5ParametricBudgetRAM.fixedAccess budgetPorts C e
  infer_instance

private theorem budget (C e n m : ℕ) :
    (4*n+3) + ((V5ParametricBudgetRAM.setupPoly budgetPorts C e).eval (n+m) +
      (V5EndpointRAM.cost n (V5ParametricBudgetRAM.D0 C e n m) (V5ParametricBudgetRAM.D0 C e n m) +
        V5CeilingTerminalRAM.cost stride n)) ≤ (time C e).eval (n+m) := by
  let d := V5ParametricBudgetRAM.D0 C e n m
  let c := (V5ParametricBudgetRAM.setupPoly budgetPorts C e).eval (n+m)
  calc
    _ = c + 11 + n * (d * (2*d+40)+29) := by
      change (4*n+3) + (c + (V5EndpointRAM.cost n d d + V5CeilingTerminalRAM.cost stride n)) = _
      simp [V5EndpointRAM.cost,V5ParametricBracketRAM.cost,V5CeilingTerminalRAM.cost,stride]
      ring
    _ ≤ c + 11 + (n+m) * (d * (2*d+40)+29) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
    _ = _ := by
      simp [time,c,d,V5ParametricBudgetRAM.ordinalPoly,V5ParametricBudgetRAM.D0,RAM.polyBound]

theorem endpoint_spec (P : Preparation I mode) (hP : P.IsPreparation) (D A : Set ℕ)
    (R : Mem → Prop) (W C e : ℕ) (oracle : Fragment)
    (endpoints : V5CeilingStep.Endpoints) (weight : ℕ → ℕ)
    (weightBase : ∀ m, R m → ∀ i : P.prepared.Agent, weight i.val = m.index 45+i.val)
    (protectedBase : 45 ∈ A)
    (supplier : Supplier P D A R W C e oracle endpoints) :
    EndpointSpec P weight D A R (fun q => ratBits q ≤ W) ((time C e).eval (I.n+I.m))
      endpoints (fragment oracle C e) := by
  constructor
  intro s w m inv hr hs hz
  dsimp only
  intro input phi
  let J := working P.prepared s
  obtain ⟨b,reserve,backup⟩ := backup_run J.n W m hs input.rows
  have bInput := input_frame backup.data (backup.frame 6 (by decide) (by decide))
    (backup.frame 8 (by decide) (by decide)) (backup.frame 10 (by decide) (by decide))
    (backup.frame 11 (by decide) (by decide)) (backup.frame 13 (by decide) (by decide)) input
  obtain ⟨u, setup, ready⟩ := V5ParametricBudgetRAM.run_setup budgetPorts C e I.n I.m
    ⟨by decide,by decide,by decide⟩ b (fun q => ratBits q ≤ W) reserve.safe_end
    ((backup.frame 41 (by decide) (by decide)).trans (supplier.2.1 m hr).1)
    ((backup.frame 42 (by decide) (by decide)).trans (supplier.2.1 m hr).2)
  obtain ⟨supp⟩ := supplier.2.2 s w m b u inv hr hs hz input phi backup ready
  have uInput := input_frame ready.data (ready.lowFrame 6 (by decide)) (ready.lowFrame 8 (by decide))
    (ready.lowFrame 10 (by decide)) (ready.lowFrame 11 (by decide)) (ready.lowFrame 13 (by decide)) bInput
  obtain ⟨t, main, stable, endPhi, values⟩ := centers_correct P hP s w inv u D A W
    (V5ParametricBudgetRAM.D0 C e I.n I.m) oracle endpoints supp setup.safe_end ready.ordinal uInput
  have keep (j : ℕ) (hj : staysIndex A j) : u.index j = m.index j := by
    obtain ⟨small, diff, ptr, cur⟩ := supplier.1 j hj
    exact (ready.lowFrame ⟨j,small⟩ (fun e => diff (congrArg Fin.val e))).trans (backup.frame _ ptr cur)
  have mask : u.index 11 = m.index 11 := keep _ (by simp [staysIndex])
  have sameData : u.data = m.data := ready.data.trans backup.data
  refine ⟨t, ((Fragment.Run.ofBlock reserve).seq (setup.seq main)).mono (budget C e I.n I.m),
    ⟨?_,?_,?_,?_⟩, ?_, ?_⟩
  · intro p
    simpa only [V5MaskRAM.cell,mask,sameData] using stable.table p
  · intro j hj
    exact (stable.index j hj).trans (keep j hj)
  · intro j hj
    simpa only [sameData] using stable.data j hj
  · simpa only [sameData] using stable.zero
  · exact endPhi.trans (by simpa only [sameData] using phi)
  · intro i
    rw [weightBase m hr i, ← keep 45 (.inl protectedBase)]
    exact values i


theorem working_dimensions (P : Preparation I mode) (hP : P.IsPreparation) (s : Mask P.prepared) :
    (working P.prepared s).n+(working P.prepared s).m ≤ 2*(I.n+I.m+1) := by
  have h : P.keptCount ≤ I.m := by simpa using Fintype.card_le_of_injective P.keptGood hP.1.injective
  change I.n+(P.keptCount+I.n) ≤ _
  omega

theorem polynomial_twice (p : Polynomial ℕ) :
    ∃ C e, ∀ x, p.eval (2*(x+1)) ≤ RAM.polyBound C e x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,e,ep⟩ := hp
    obtain ⟨D,f,fq⟩ := hq
    refine ⟨C+D,max e f,?_⟩
    intro x
    rw [Polynomial.eval_add]
    exact (Nat.add_le_add (ep x) (fq x)).trans (V5RamSize.polyBound_add_le _ _ _ _ _)
  | monomial e c =>
    refine ⟨c*2^e,e,?_⟩
    intro x
    simp [Polynomial.eval_monomial,RAM.polyBound,mul_pow,Nat.mul_assoc]

end EF1FPO.StronglyPolynomial.EndpointPass.Ambient
