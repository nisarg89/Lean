import FairDivision.Cake.Protocol.IntervalProgram
import FairDivision.Cake.Algorithms.Copies

/-! Coupled raw replay for the deterministic repeated-copies reduction. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.CopiesReplay

open FairDivision.Cake
open Set MeasureTheory

def virtualProfile {n : ℕ} (hn : 2 ≤ n) (profile : RobertsonWebb.Profile (Agent n)) : RobertsonWebb.Profile (Agent n) :=
  fun i => Copies.repeatedValuation (profile i) (n-1) (by omega)

def transferTree {n : ℕ} {α : Type} (r : ℕ) : IntervalProgram n α → IntervalProgram n α
  | .done a => .done a
  | .ask q k => .ask (Copies.translateQuery r q)
      (fun a => transferTree r (k (Copies.translateReply r q a)))

def transferHistory {n : ℕ} (r : ℕ) (oracle : RobertsonWebb.Oracle (Agent n)) :
    RobertsonWebb.History (Agent n) → RobertsonWebb.History (Agent n)
  | [] => []
  | ⟨q, _⟩ :: past =>
    let history := transferHistory r oracle past
    let request := Copies.translateQuery r q
    ⟨request, oracle history request⟩ :: history

def virtualOracle {n : ℕ} (hn : 2 ≤ n) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) : RobertsonWebb.Oracle (Agent n) := by
  classical
  exact fun h q =>
    let reply := Copies.translateReply (n-1) q
      (oracle (transferHistory (n-1) oracle h) (Copies.translateQuery (n-1) q))
    if q.Valid (virtualProfile hn profile) reply then reply
    else Classical.choose (q.exists_valid (virtualProfile hn profile))

theorem virtualOracle_valid {n : ℕ} (hn : 2 ≤ n) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) :
    (virtualOracle hn profile oracle).Valid (virtualProfile hn profile) := by
  intro h q
  unfold virtualOracle
  dsimp only
  split
  · assumption
  · exact Classical.choose_spec (q.exists_valid _)

def KnownProjection {n : ℕ} (r : ℕ) (before after : RobertsonWebb.History (Agent n)) : Prop :=
  ∀ x, BoundaryKnown before x → BoundaryKnown after (Copies.projectPoint r x)

private def ValidPrefix {n : ℕ} (profile : RobertsonWebb.Profile (Agent n)) (h : RobertsonWebb.History (Agent n)) :
    RobertsonWebb.Query (Agent n) → Prop
  | .eval _ a b _ => a = 0 ∧ BoundaryKnown h b
  | .cut i a t => a = 0 ∧ ∃ x, RobertsonWebb.IsCut profile i a t x

private theorem suffix_uniq {α : Type} {l r all : List α} (hl : l <:+ all) (hr : r <:+ all)
    (he : l.length = r.length) : l = r := by
  obtain ⟨p, hp⟩ := hl
  obtain ⟨q, hq⟩ := hr
  exact (List.append_inj' (hp.trans hq.symm) he).2

private theorem peelTrace {n : ℕ} (profile : RobertsonWebb.Profile (Agent n)) {h g : RobertsonWebb.History (Agent n)}
    {q : RobertsonWebb.Query (Agent n)} {a : q.Reply}
    (trace : PrefixTrace profile h g) (stepUsed : ⟨q,a⟩ :: h <:+ g) :
    ValidPrefix profile h q ∧ PrefixTrace profile h (⟨q,a⟩ :: h) ∧
      PrefixTrace profile (⟨q,a⟩ :: h) g := by
  cases trace with
  | nil h =>
    have H := stepUsed.length_le
    simp at H
  | @eval h g i x ordered hx tail =>
    let e : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) :=
      ⟨.eval i 0 x ordered, (profile i).value 0 x⟩
    have he : ⟨q,a⟩ :: h = e :: h := suffix_uniq stepUsed tail.preserves (by simp)
    have hq : q = .eval i 0 x ordered := congrArg Sigma.fst (List.cons.inj he).1
    exact ⟨hq.symm ▸ ⟨rfl, hx⟩, he.symm ▸ .eval i x ordered hx (.nil _), he.symm ▸ tail⟩
  | @cut h g i amount x hx tail =>
    let e : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) := ⟨.cut i 0 amount, some x⟩
    have he : ⟨q,a⟩ :: h = e :: h := suffix_uniq stepUsed tail.preserves (by simp)
    have hq : q = .cut i 0 amount := congrArg Sigma.fst (List.cons.inj he).1
    exact ⟨hq.symm ▸ ⟨rfl, x, hx⟩, he.symm ▸ .cut i amount x hx (.nil _), he.symm ▸ tail⟩

private theorem run_suffix {n : ℕ} {α : Type}
    (tree : IntervalProgram n α) (oracle : RobertsonWebb.Oracle (Agent n)) (h : RobertsonWebb.History (Agent n)) :
    h <:+ (tree.run oracle h).2 := by
  induction tree generalizing h with
  | done => exact List.suffix_rfl
  | ask q next ih =>
    exact (List.suffix_cons _ _).trans (ih _ _)

theorem KnownProjection.nil {n : ℕ} (r : ℕ) :
    KnownProjection (n := n) r [] [] := by
  intro x hx
  rcases hx with rfl | rfl | ⟨_, he, _⟩
  · exact Or.inl (Subtype.ext (by simp [Copies.projectPoint]))
  · exact Or.inl (Subtype.ext (by simp [Copies.projectPoint]))
  · simp at he

private theorem oracle_default_removed {n : ℕ} (hn : 2 ≤ n) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (h : RobertsonWebb.History (Agent n)) (q : RobertsonWebb.Query (Agent n))
    (ok : let r := n-1
      q.Valid (virtualProfile hn profile) (Copies.translateReply r q
        (oracle (transferHistory r oracle h) (Copies.translateQuery r q)))) :
    virtualOracle hn profile oracle h q =
      Copies.translateReply (n-1) q (oracle (transferHistory (n-1) oracle h) (Copies.translateQuery (n-1) q)) := by
  unfold virtualOracle
  rw [ite_eq_left ok]

private theorem transferStep {n : ℕ} (hn : 2 ≤ n) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (q : RobertsonWebb.Query (Agent n))
    (known : KnownProjection (n-1) h (transferHistory (n-1) oracle h))
    (legal : ValidPrefix (virtualProfile hn profile) h q) :
    let r := n-1
    let prev := transferHistory r oracle h
    let virtual := virtualOracle hn profile oracle h q
    let event := (⟨q,virtual⟩ : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)))
    let next := transferHistory r oracle (event :: h)
    virtual = Copies.translateReply r q (oracle prev (Copies.translateQuery r q)) ∧
      PrefixTrace profile prev next ∧ KnownProjection r (event :: h) next ∧
      AddedCuts prev next = AddedCuts h (event :: h) ∧
      AddedEvals prev next = AddedEvals h (event :: h) := by
  let r := n-1
  let prev := transferHistory r oracle h
  have hr : 0 < r := by dsimp [r]; omega
  cases q with
  | eval i a b ordered =>
    obtain ⟨ha,hb⟩ := legal
    subst a
    let req : RobertsonWebb.Query (Agent n) :=
      .eval i 0 (Copies.projectPoint r b) (Copies.projectPoint r b).2.1
    have hread : oracle prev req = (profile i).value 0 (Copies.projectPoint r b) := ho prev req
    have hTranslate : (.eval i 0 b ordered : RobertsonWebb.Query (Agent n)).Valid
        (virtualProfile hn profile) (Copies.translateReply r (.eval i 0 b ordered) (oracle prev req)) := by
      rw [hread]
      exact Copies.translateEval_spec (profile i) hr b
    have hReply := oracle_default_removed hn profile oracle h (.eval i 0 b ordered) hTranslate
    let next : RobertsonWebb.History (Agent n) := ⟨req, oracle prev req⟩ :: prev
    have ht : PrefixTrace profile prev next := by
      change PrefixTrace profile prev (⟨req,oracle prev req⟩ :: prev)
      rw [hread]
      exact .eval i _ _ (known b hb) (.nil _)
    refine ⟨hReply, ht, ?_, ?_, ?_⟩
    · intro x hx
      apply ht.preservesKnown
      apply known
      rcases hx with he | he | ⟨e, hm, he⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · rcases List.mem_cons.mp hm with hr | hr
        · rw [hr] at he
          simp [eventPoint] at he
        · exact Or.inr (Or.inr ⟨e,hr,he⟩)
    · simp [AddedCuts, transferHistory, Copies.translateQuery, isCutEvent]
    · simp only [AddedEvals, transferHistory, Copies.translateQuery, List.filter_cons, isEvalEvent,
        ite_true, List.length_cons, Nat.add_sub_cancel_left]
  | cut i a amount =>
    obtain ⟨ha, hExists⟩ := legal
    subst a
    let req := Copies.translateQuery r (.cut i 0 amount)
    let target := Copies.fractionalPart ((r : ℝ)*amount)
    have hpfeasible : ∃ x, RobertsonWebb.IsCut profile i 0 target x :=
      (RobertsonWebb.Query.cut_feasible_iff profile i 0 target).mpr
        (Copies.translateCut_feasible (profile i) r amount)
    have ha := (RobertsonWebb.Query.cut_feasible_iff (virtualProfile hn profile) i 0 amount).mp hExists
    have ha' : amount ∈ Icc 0 1 := by
      change 0 ≤ amount ∧ amount ≤ (virtualProfile hn profile i).value 0 1 at ha
      simpa using ha
    cases hread : oracle prev req with
    | none =>
      have H := ho prev req
      rw [hread] at H
      exact False.elim (H hpfeasible)
    | some y =>
      have hvalid := ho prev req
      rw [hread] at hvalid
      change RobertsonWebb.IsCut profile i 0 target y at hvalid
      let rV := Copies.translateReply r (.cut i 0 amount) (some y)
      let x := rV.getD 0
      have hX : rV = some x := rfl
      obtain ⟨hval, hx⟩ := Copies.translateCut_spec (profile i) hr ha' y hvalid.2
      have hval' : (virtualProfile hn profile i).value 0 x = amount := hval
      have hxt : Copies.projectPoint r x = 0 ∨ Copies.projectPoint r x = y := hx
      have hTranslate : (.cut i 0 amount : RobertsonWebb.Query (Agent n)).Valid
          (virtualProfile hn profile) (Copies.translateReply r (.cut i 0 amount) (oracle prev req)) := by
        rw [hread]
        change (.cut i 0 amount : RobertsonWebb.Query (Agent n)).Valid (virtualProfile hn profile) rV
        rw [hX]
        exact ⟨x.2.1,hval'⟩
      have hReply := oracle_default_removed hn profile oracle h (.cut i 0 amount) hTranslate
      have hVirt : virtualOracle hn profile oracle h (.cut i 0 amount) = some x := by
        rw [hReply]
        change Copies.translateReply r (.cut i 0 amount) (oracle prev req) = _
        rwa [hread]
      let next : RobertsonWebb.History (Agent n) := ⟨req,oracle prev req⟩ :: prev
      have ht : PrefixTrace profile prev next := by
        change PrefixTrace profile prev (⟨req,oracle prev req⟩ :: prev)
        rw [hread]
        exact .cut i target y hvalid (.nil _)
      refine ⟨hReply, ht, ?_, ?_, ?_⟩
      · intro z hz
        rcases hz with he | he | ⟨e, he, hev⟩
        · exact ht.preservesKnown (known z (Or.inl he))
        · exact ht.preservesKnown (known z (Or.inr (Or.inl he)))
        · rcases List.mem_cons.mp he with he | he
          · rw [he] at hev
            change virtualOracle hn profile oracle h (.cut i 0 amount) = some z at hev
            rw [hVirt] at hev
            obtain rfl := Option.some.inj hev
            rcases hxt with haz | hay
            · exact Or.inl haz
            · rw [hay]
              refine Or.inr (Or.inr ⟨⟨req, oracle prev req⟩, List.mem_cons_self .., ?_⟩)
              exact hread
          · exact ht.preservesKnown (known z (Or.inr (Or.inr ⟨e,he,hev⟩)))
      · simp only [AddedCuts, transferHistory, Copies.translateQuery, List.filter_cons, isCutEvent,
          ite_true, List.length_cons, Nat.add_sub_cancel_left]
      · simp [AddedEvals, transferHistory, Copies.translateQuery, isEvalEvent]

/-- Correctness of the raw tree and exact correspondence of the two cost
counters. The projection invariant tracks all available virtual boundaries. -/
theorem transferTree_spec {n : ℕ} {α : Type} (hn : 2 ≤ n) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (tree : IntervalProgram n α) (h : RobertsonWebb.History (Agent n))
    (known : KnownProjection (n-1) h (transferHistory (n-1) oracle h))
    (trace : PrefixTrace (virtualProfile hn profile) h
      (tree.run (virtualOracle hn profile oracle) h).2) :
    let virtual := tree.run (virtualOracle hn profile oracle) h
    let physical := (transferTree (n-1) tree).run oracle (transferHistory (n-1) oracle h)
    physical.1 = virtual.1 ∧ physical.2 = transferHistory (n-1) oracle virtual.2 ∧
      PrefixTrace profile (transferHistory (n-1) oracle h) physical.2 ∧
      KnownProjection (n-1) virtual.2 physical.2 ∧
      AddedCuts (transferHistory (n-1) oracle h) physical.2 = AddedCuts h virtual.2 ∧
      AddedEvals (transferHistory (n-1) oracle h) physical.2 = AddedEvals h virtual.2 := by
  induction tree generalizing h with
  | done =>
    refine ⟨rfl,rfl,.nil _,known,?_,?_⟩
    · simp [transferTree, IntervalProgram.run, AddedCuts]
    · simp [transferTree, IntervalProgram.run, AddedEvals]
  | ask q next ih =>
    let r := n-1
    let voracle := virtualOracle hn profile oracle
    let vReply := voracle h q
    let hNext : RobertsonWebb.History (Agent n) := ⟨q,vReply⟩ :: h
    let virtual := (next vReply).run voracle hNext
    change PrefixTrace (virtualProfile hn profile) h virtual.2 at trace
    have hSuffix : hNext <:+ virtual.2 := run_suffix (next vReply) voracle hNext
    obtain ⟨hlegal, htV, htTail⟩ := peelTrace (virtualProfile hn profile) trace hSuffix
    obtain ⟨hvReply, htP, hKnown, hC, hE⟩ := transferStep hn profile oracle ho h q known hlegal
    let ph := transferHistory r oracle h
    let phNext := transferHistory r oracle hNext
    let pr := (transferTree r (next vReply)).run oracle phNext
    have hr : (transferTree r (.ask q next)).run oracle ph = pr := by
      have hReply : Copies.translateReply r q (oracle ph (Copies.translateQuery r q)) = vReply :=
        hvReply.symm
      change (transferTree r (next (Copies.translateReply r q
        (oracle ph (Copies.translateQuery r q))))).run oracle
          (⟨Copies.translateQuery r q, oracle ph (Copies.translateQuery r q)⟩ :: ph) = pr
      rw [hReply]
      rfl
    obtain ⟨heq, hh, ht, hk, cTail, eTail⟩ := ih vReply hNext hKnown htTail
    dsimp only
    change ((transferTree r (.ask q next)).run oracle ph).1 = virtual.1 ∧ _
    rw [hr]
    refine ⟨heq, hh, htP.trans ht, hk, ?_, ?_⟩
    · have hLeft : AddedCuts ph pr.2 = AddedCuts ph phNext + AddedCuts phNext pr.2 :=
        htP.addedCuts_trans ht
      have hRight : AddedCuts h virtual.2 = AddedCuts h hNext + AddedCuts hNext virtual.2 :=
        htV.addedCuts_trans htTail
      change AddedCuts ph pr.2 = AddedCuts h virtual.2
      rw [hLeft,hRight]
      exact congrArg₂ (·+·) hC cTail
    · have hLeft : AddedEvals ph pr.2 = AddedEvals ph phNext + AddedEvals phNext pr.2 :=
        htP.addedEvals_trans ht
      have hRight : AddedEvals h virtual.2 = AddedEvals h hNext + AddedEvals hNext virtual.2 :=
        htV.addedEvals_trans htTail
      change AddedEvals ph pr.2 = AddedEvals h virtual.2
      rw [hLeft,hRight]
      exact congrArg₂ (·+·) hE eTail

end FairDivision.Cake.CopiesReplay
