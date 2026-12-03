import EF1FPO.StronglyPolynomial.ParametricBracketRAM

/-! The same native fragment runs one exact endpoint search per input agent.
The ordinary solver selects its distinguished agent using the loop register. -/

set_option autoImplicit false

namespace EF1FPO.V5EndpointRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Parametric (Tree)
open V5ParametricBracket (Ordinary Sound roots)
open V5ParametricBracketRAM (OracleRun Safe Scratch)
open V5RamSize (Height)

abbrev Mem := Memory ℚ

structure Layout where
  bracket : V5ParametricBracketRAM.Layout
  agent : ℕ
  agents : ℕ
  rootBase : ℕ
  rootPtr : ℕ

def LocalIndex (L : Layout) (a : ℕ) : Prop := a = L.agent ∨ a = L.rootPtr

def rootCell (L : Layout) (m : Mem) (i : ℕ) : ℕ := m.index L.rootBase + i

def DataWrite (L : Layout) (S : Scratch) (n : ℕ) (m : Mem) (a : ℕ) : Prop :=
  V5ParametricBracketRAM.dataWrites L.bracket S a ∨ ∃ i : Fin n, a = rootCell L m i.val

def IndexWrite (L : Layout) (S : Scratch) (a : ℕ) : Prop :=
  V5ParametricBracketRAM.indexWrites L.bracket S a ∨ LocalIndex L a

abbrev Frame (L : Layout) (S : Scratch) (n : ℕ) (m t : Mem) :=
  V5ParametricProbe.Frame (DataWrite L S n m) (IndexWrite L S) m t

structure Placement (L : Layout) (S : Scratch) (n : ℕ) (m : Mem) : Prop where
  bracket : V5ParametricBracketRAM.Away L.bracket S
  distinct : L.agent ≠ L.rootPtr
  bracketIndex : ∀ a, LocalIndex L a → ¬ V5ParametricBracketRAM.indexWrites L.bracket S a
  agents : ¬ IndexWrite L S L.agents
  rootBase : ¬ IndexWrite L S L.rootBase
  rootTape : ∀ i : Fin n, ¬ V5ParametricBracketRAM.dataWrites L.bracket S (rootCell L m i.val)

structure Service (L : Layout) (S : Scratch) (n W H D C : ℕ) (oracle : Fragment)
    (m : Mem) (T : Fin n → ℝ) (ordinary : Fin n → Ordinary) (tree : Fin n → Tree) : Prop where
  treeSound : ∀ i, Sound (ordinary i) (tree i)
  treeHeight : ∀ i, (tree i).height ≤ D
  rootHeight : ∀ i r, r ∈ roots (tree i) → Height H r
  positive : ∀ i, 0 < T i
  closed : ∀ i (q : ℚ), 0 < q → ((ordinary i q none).verdict = true ↔ (q : ℝ) ≤ T i)
  oracleRun : ∀ (i : Fin n) (s : Mem), Frame L S n m s → s.index L.agent = i.val →
    OracleRun L.bracket S W H (ordinary i) oracle C s

def advance (L : Layout) : Block :=
  .straight [.store L.rootPtr L.bracket.probe.best, .incr L.rootPtr L.rootPtr]

def body (L : Layout) (oracle : Fragment) : Fragment :=
  (V5ParametricBracketRAM.fragment L.bracket oracle).seq (.ofBlock (advance L))

def fragment (L : Layout) (oracle : Fragment) : Fragment :=
  (Fragment.ofBlock (.op (.addrCopy L.rootPtr L.rootBase))).seq
    (.forRange L.agent L.agents (body L oracle))

def cost (n D C : ℕ) : ℕ := 3 + n * (V5ParametricBracketRAM.cost D C + 5)

theorem closed_of_rational (tree : Tree) (ordinary : Ordinary) (T : ℝ)
    (sound : Sound ordinary tree)
    (closed : ∀ q : ℚ, 0 < q → ((ordinary q none).verdict = true ↔ (q : ℝ) ≤ T)) :
    ∀ t : ℝ, 0 < t → (tree.evalReal t = true ↔ t ≤ T) := by
  intro t ht
  obtain ⟨l, hl, hstab⟩ := tree.evalReal_left t
  have agree (q : ℚ) (hq : max l 0 < (q : ℝ)) (hqt : (q : ℝ) ≤ t) :
      tree.evalReal t = true ↔ (q : ℝ) ≤ T := by
    have hq₀ : 0 < q := Rat.cast_pos.mp ((le_max_right _ _).trans_lt hq)
    rw [← hstab _ ((le_max_left _ _).trans_lt hq) hqt, Tree.evalReal_cast, ← (sound q hq₀ none).1]
    exact closed q hq₀
  by_cases hc : t ≤ T
  · obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (max_lt hl ht)
    exact iff_of_true ((agree q hq hqt.le).mpr (hqt.le.trans hc)) hc
  · have hTt : T < t := lt_of_not_ge hc
    obtain ⟨q, hq, hqt⟩ := exists_rat_btwn (max_lt (max_lt hl ht) hTt)
    have hqT : T < (q : ℝ) := (le_max_right _ _).trans_lt hq
    exact iff_of_false (fun h => hqT.not_ge ((agree q ((le_max_left _ _).trans_lt hq) hqt.le).mp h)) hc

instance fixedAccess (L : Layout) (oracle : Fragment) [oracle.FixedAccess] : (fragment L oracle).FixedAccess := by
  unfold fragment body advance
  infer_instance

private structure LoopInv (L : Layout) (S : Scratch) (n W D : ℕ) (m : Mem)
    (T : Fin n → ℝ) (j : ℕ) (s : Mem) : Prop where
  safe : Safe W s
  frame : Frame L S n m s
  agent : s.index L.agent = j
  rootPtr : s.index L.rootPtr = rootCell L m j
  limit : s.index L.bracket.limit = D
  rows : ∀ i : Fin n, i.val < j → (s.data (rootCell L m i.val) : ℝ) = T i

theorem endpoint_run
    (L : Layout) (S : Scratch) (n W H D C : ℕ) (oracle : Fragment)
    (m : Mem) (T : Fin n → ℝ) (ordinary : Fin n → Ordinary) (tree : Fin n → Tree)
    (hplace : Placement L S n m) (hservice : Service L S n W H D C oracle m T ordinary tree)
    (hsafe : Safe W m) (agents : m.index L.agents = n) (limit : m.index L.bracket.limit = D)
    (width : 4*H+7 ≤ W) :
    ∃ t : Mem, (fragment L oracle).Run (fun q => ratBits q ≤ W) m (cost n D C) t ∧
      Frame L S n m t ∧ t.index L.bracket.limit = D ∧
      ∀ i : Fin n, (t.data (rootCell L m i.val) : ℝ) = T i := by
  let start := m.putIndex L.rootPtr (m.index L.rootBase)
  have safeStart : Safe W start := hsafe.putIndex _ _
  have init : (Fragment.ofBlock (.op (.addrCopy L.rootPtr L.rootBase))).Run
      (fun q => ratBits q ≤ W) m 1 start := .ofBlock (Block.Eval.op_addrCopy m _ _ hsafe safeStart)
  have ptrOther : L.bracket.limit ≠ L.rootPtr := by
    intro eq
    have bad := hplace.bracketIndex _ (.inr eq)
    exact bad (.inl (by unfold V5ParametricBracketRAM.localIndex V5ParametricBracketRAM.Layout.limit; omega))
  have agentOther : L.bracket.limit ≠ L.agent := by
    intro eq
    have bad := hplace.bracketIndex _ (.inl eq)
    exact bad (.inl (by unfold V5ParametricBracketRAM.localIndex V5ParametricBracketRAM.Layout.limit; omega))
  have initial : LoopInv L S n W D m T 0 (start.putIndex L.agent 0) := by
    refine ⟨safeStart.putIndex _ _,⟨fun _ _ => rfl,?_⟩,by simp, ?_, ?_, ?_⟩
    · intro j hj
      have na : j ≠ L.agent := fun e => hj (.inr (.inl e))
      have np : j ≠ L.rootPtr := fun e => hj (.inr (.inr e))
      simp [start, na, np]
    · simp [start, hplace.distinct.symm, rootCell]
    · simp [start, agentOther, ptrOther, limit]
    · intro i hi
      omega
  let B := V5ParametricBracketRAM.cost D C
  obtain ⟨t, run, endState⟩ := Fragment.Run.forRange_invariant (P := fun q => ratBits q ≤ W) L.agent L.agents n (B+2)
    (body L oracle) (LoopInv L S n W D m T) start safeStart initial (by
      intro j s h
      exact ⟨h.safe, h.agent, (h.frame.index_eq _ hplace.agents).trans agents⟩) (by
      intro j hj s h
      let i : Fin n := ⟨j, hj⟩
      have law : V5ParametricBracketRAM.OracleLaw (ordinary i) (T i) H := by
        constructor
        · intro q k r qp report
          exact V5ParametricBracket.captured_root (ordinary i) (tree i) H
            (hservice.treeSound i) (hservice.rootHeight i) qp report
        · exact hservice.closed i
      have ready := hservice.oracleRun i s h.frame h.agent
      obtain ⟨u, main, bound, hframe, lim⟩ := V5ParametricBracketRAM.replay L.bracket S W H D C (ordinary i) oracle s s (T i)
        hplace.bracket law ready h.safe ⟨fun _ _ => rfl, fun _ _ => rfl⟩ h.limit (hservice.positive i) width
      have closed := closed_of_rational (tree i) (ordinary i) (T i) (hservice.treeSound i) (hservice.closed i)
      have recovered := V5ParametricBracket.exactEndpoint (ordinary i) (tree i) D H (hservice.treeSound i)
        (hservice.treeHeight i) (hservice.rootHeight i) (T i) (hservice.positive i) closed
      have exactVal : (u.data L.bracket.probe.best : ℝ) = T i := by
        rw [bound.1]
        exact recovered.1
      have holdPtr : u.index L.rootPtr = rootCell L m j :=
        (hframe.index_eq _ (hplace.bracketIndex _ (.inr rfl))).trans h.rootPtr
      have holdAgent : u.index L.agent = j :=
        (hframe.index_eq _ (hplace.bracketIndex _ (.inl rfl))).trans h.agent
      let stored := u.putData (u.index L.rootPtr) (u.data L.bracket.probe.best)
      let next := stored.putIndex L.rootPtr (stored.index L.rootPtr + 1)
      have su : Safe W u := main.safe_end
      have ss : Safe W stored := su.putData _ (su _)
      have sn : Safe W next := ss.putIndex _ _
      have write : Block.Eval (Safe W) (advance L) u 2 next :=
        (Block.Eval.op_store u _ _ main.safe_end ss).seq
          ((Block.Eval.op_incr stored _ _ ss sn).seq (.skip sn))
      refine ⟨next, main.seq (.ofBlock write), sn, ⟨?_,?_⟩, ?_, ?_, ?_, ?_⟩
      · intro a ha
        have hf : ¬ V5ParametricBracketRAM.dataWrites L.bracket S a := fun hp => ha (.inl hp)
        have hne : a ≠ u.index L.rootPtr := fun e => ha (.inr ⟨i, e.trans holdPtr⟩)
        simpa [next, stored, hne] using (hframe.data_eq a hf).trans (h.frame.data_eq a ha)
      · intro a ha
        have hf : ¬ V5ParametricBracketRAM.indexWrites L.bracket S a := fun hp => ha (.inl hp)
        have na : a ≠ L.agent := fun e => ha (.inr (.inl e))
        have np : a ≠ L.rootPtr := fun e => ha (.inr (.inr e))
        simpa [next, stored, na, np] using (hframe.index_eq a hf).trans (h.frame.index_eq a ha)
      · simp [next,stored,hplace.distinct,holdAgent]
      · simp [next,stored,hplace.distinct.symm,holdPtr,rootCell,Nat.add_assoc]
      · simp [next,stored,agentOther,ptrOther,lim]
      · intro a ha
        have core : (stored.data (rootCell L m a.val) : ℝ) = T a := by
          by_cases e : a = i
          · subst a
            simpa [stored, holdPtr, i] using exactVal
          · have ne : a.val ≠ j := fun eq => e (Fin.ext eq)
            have hlt : a.val < j := by omega
            have elsewhere : rootCell L m a.val ≠ u.index L.rootPtr := by
              rw [holdPtr]
              unfold rootCell
              omega
            have old := h.rows a hlt
            rw [← hframe.data_eq _ (hplace.rootTape a)] at old
            simpa [stored, elsewhere] using old
        simpa [next] using core)
  refine ⟨t, (init.seq run).mono ?_, endState.frame, endState.limit, fun i => endState.rows i i.isLt⟩
  unfold cost B
  rw [show V5ParametricBracketRAM.cost D C + 2 + 3 = V5ParametricBracketRAM.cost D C + 5 by omega]
  omega

end EF1FPO.V5EndpointRAM
