import EF1FPO.StronglyPolynomial.ParametricBracketRAM
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

/-! Preserve the outer ceiling descriptors around a complete ordinary call. -/

set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.StrictCallFrame

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5ParametricBracketRAM (Safe Report Scratch oracleData oracleIndex)
open V5ParametricBracket (Response)

abbrev Mem := Memory ℚ
abbrev Frame := V5ParametricProbe.Frame

def bracket : V5ParametricBracketRAM.Layout := ⟨480, 500⟩
def backupPointer : ℕ := 484
def slots : List (ℕ × ℕ) := [(6,450),(8,452),(9,454),(10,456),(11,458),(12,460),
  (13,462),(15,464),(24,466),(28,468),(38,470),(41,472),(42,474),(43,476),(44,478),(45,480),(46,482)]

def outerIndex (j : ℕ) : Prop := j ∈ slots.map Prod.fst
def savedIndex (j : ℕ) : Prop := j ∈ slots.map Prod.snd

def scratch (raw : Scratch) (base : ℕ) : Scratch :=
  ⟨fun j => (j = base ∨ raw.data j) ∧ j ≠ 6 ∧ j ≠ 7,
    fun j => (savedIndex j ∨ raw.index j) ∧ ¬ outerIndex j⟩

def saveOps : List Boot.AddressOp := slots.map fun (j,b) => .copy b j
def restoreOps : List Boot.AddressOp := slots.map fun (j,b) => .copy j b

def saveBlock : Block := .seq (Boot.program saveOps) (.op (.store backupPointer 6))
def restoreBlock : Block := .seq (Boot.program restoreOps)
  (.straight [.load 6 backupPointer, .const 7 0])

def fragment (raw : Fragment) : Fragment :=
  .seq (.ofBlock saveBlock) (.seq raw (.ofBlock restoreBlock))

structure Saved (s t : Mem) : Prop where
  base : t.index backupPointer = s.index backupPointer
  phi : t.data (s.index backupPointer) = s.data 6
  copy : ∀ p ∈ slots, t.index p.2 = s.index p.1
  frame : Frame (· = s.index backupPointer) savedIndex s t

structure Placement (raw : Scratch) (s : Mem) : Prop where
  backup : 512 ≤ s.index backupPointer
  scalar : ¬ raw.data (s.index backupPointer)
  pointer : ¬ raw.index backupPointer
  indexes : ∀ j, savedIndex j → ¬ raw.index j

instance fixedAccess (raw : Fragment) [raw.FixedAccess] : (fragment raw).FixedAccess := by
  unfold fragment saveBlock restoreBlock
  infer_instance

private theorem saved_copy (s : Mem) (p : ℕ × ℕ) (hp : p ∈ slots) :
    (Boot.applyOps saveOps s).index p.2 = s.index p.1 := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Boot.applyOps,saveOps,slots,Boot.AddressOp.apply]

private theorem restored_copy (s : Mem) (p : ℕ × ℕ) (hp : p ∈ slots) :
    (Boot.applyOps restoreOps s).index p.1 = s.index p.2 := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Boot.applyOps,restoreOps,slots,Boot.AddressOp.apply]

private theorem saved_frame (s : Mem) (j : ℕ) (hj : ¬ savedIndex j) :
    (Boot.applyOps saveOps s).index j = s.index j := by
  simp [savedIndex,slots,not_or] at hj
  simp [Boot.applyOps,saveOps,slots,Boot.AddressOp.apply,hj]

private theorem restored_frame (s : Mem) (j : ℕ) (hj : ¬ outerIndex j) :
    (Boot.applyOps restoreOps s).index j = s.index j := by
  simp [outerIndex,slots,not_or] at hj
  simp [Boot.applyOps,restoreOps,slots,Boot.AddressOp.apply,hj]

theorem save_run (W : ℕ) (s : Mem) (hs : Safe W s) :
    ∃ t, Block.Eval (Safe W) saveBlock s 18 t ∧ Saved s t := by
  let a := Boot.applyOps saveOps s
  let t := a.putData (a.index backupPointer) (a.data 6)
  have run := Boot.ops_spec (fun q => ratBits q ≤ W) saveOps s hs
  have ha : Safe W a := run.safe_end
  have ht : Safe W t := ha.putData _ (ha 6)
  have hptr : a.index backupPointer = s.index backupPointer := saved_frame s _ (by unfold savedIndex; decide)
  refine ⟨t,run.seq (Block.Eval.op_store a _ _ ha ht),⟨hptr,?_,?_,?_⟩⟩
  · simp [t,hptr,a]
  · intro p hp
    exact saved_copy s p hp
  · refine ⟨fun j hj => ?_, fun j hj => saved_frame s j hj⟩
    simp [t,hptr,hj,a]

theorem wrap_run (raw : Fragment) (S : Scratch) (W C : ℕ) (response : Response) (s : Mem)
    (hs : Safe W s) (zero : s.data 7 = 0) (place : Placement S s)
    (inner : ∀ t, Saved s t → Safe W t → ∃ u,
      raw.Run (fun q => ratBits q ≤ W) t C u ∧ Report bracket response u ∧
      Frame (oracleData bracket S) (oracleIndex bracket S) t u) :
    ∃ v, (fragment raw).Run (fun q => ratBits q ≤ W) s (C+37) v ∧ Report bracket response v ∧
      Frame (oracleData bracket (scratch S (s.index backupPointer)))
        (oracleIndex bracket (scratch S (s.index backupPointer))) s v := by
  obtain ⟨t,init,save⟩ := save_run W s hs
  obtain ⟨u,body,responseRaw,hf⟩ := inner t save init.safe_end
  let a := Boot.applyOps restoreOps u
  let b := a.putData 6 (a.data (a.index backupPointer))
  let v := b.putData 7 0
  have hd : a.data = u.data := Boot.ops_data _ _
  have rawPtr : u.index backupPointer = s.index backupPointer :=
    (hf.index_eq _ (by exact fun h => h.elim (by decide) place.pointer)).trans save.base
  have outPtr : a.index backupPointer = s.index backupPointer :=
    (restored_frame u _ (by unfold outerIndex; decide)).trans rawPtr
  have rawPhi : u.data (s.index backupPointer) = s.data 6 :=
    (hf.data_eq _ (by
      intro bad
      rcases bad with e | e | e
      · have h := place.backup
        norm_num [bracket,V5ParametricBracketRAM.Layout.probe,V5ParametricProbe.Layout.verdict] at e
        omega
      · have h := place.backup
        norm_num [bracket,V5ParametricBracketRAM.Layout.captured] at e
        omega
      · exact place.scalar e)).trans save.phi
  have rawSaved (p : ℕ × ℕ) (hp : p ∈ slots) : u.index p.2 = s.index p.1 := by
    have index : savedIndex p.2 := List.mem_map.mpr ⟨p,hp,rfl⟩
    have noFound : p.2 ≠ bracket.found := by
      intro e
      rw [e] at index
      exact (by unfold savedIndex; decide : ¬savedIndex bracket.found) index
    exact (hf.index_eq _ (fun e => e.elim noFound (place.indexes _ index))).trans (save.copy _ hp)
  have restore := Boot.ops_spec (fun q => ratBits q ≤ W) restoreOps u body.safe_end
  have ha : Safe W a := restore.safe_end
  have hb : Safe W b := ha.putData _ (ha _)
  have hv : Safe W v := hb.putData _ (zero ▸ hs 7)
  have er : Block.Eval (Safe W) restoreBlock u 19 v := restore.seq
    ((Block.Eval.op_load a _ _ ha hb).seq ((Block.Eval.op_const b _ _ hb hv).seq (.skip hv)))
  have pending : (fragment raw).Run (fun q => ratBits q ≤ W) s (18+(C+19)) v :=
    (Fragment.Run.ofBlock init).seq (body.seq (Fragment.Run.ofBlock er))
  have restoreData (j : ℕ) (h6 : j ≠ 6) (h7 : j ≠ 7) : v.data j = u.data j := by
    simp [v,b,h6,h7,hd]
  have restoreIndex (j : ℕ) (hj : ¬ outerIndex j) : v.index j = u.index j := restored_frame u j hj
  have eqPhi : v.data 6 = s.data 6 := by
    simp [v,b,outPtr,hd,rawPhi]
  have eqZero : v.data 7 = s.data 7 := by
    simp [v,zero]
  refine ⟨v,pending.mono (by omega),?_,⟨?_,?_⟩⟩
  · refine ⟨(restoreData _ (by decide) (by decide)).trans responseRaw.1,?_⟩
    cases e : response.next with
    | none =>
      have h : u.index bracket.found = 0 := by simpa [e] using responseRaw.2
      simpa [e] using (restoreIndex bracket.found (by unfold outerIndex; decide)).trans h
    | some r =>
      have h : u.index bracket.found = 1 ∧ u.data bracket.captured = r := by simpa [e] using responseRaw.2
      have ff : v.index bracket.found = 1 := (restoreIndex _ (by unfold outerIndex; decide)).trans h.1
      have cp : v.data bracket.captured = r := (restoreData _ (by decide) (by decide)).trans h.2
      simpa [e] using And.intro ff cp
  · intro j hj
    by_cases h6 : j = 6
    · subst j; exact eqPhi
    by_cases h7 : j = 7
    · subst j; exact eqZero
    have nb : j ≠ s.index backupPointer := fun e => hj (.inr (.inr ⟨.inl e,h6,h7⟩))
    have nr : ¬ oracleData bracket S j := by
      intro bad
      rcases bad with e | e | e
      · exact hj (.inl e)
      · exact hj (.inr (.inl e))
      · exact hj (.inr (.inr ⟨.inr e,h6,h7⟩))
    exact (restoreData _ h6 h7).trans ((hf.data_eq _ nr).trans (save.frame.data_eq _ nb))
  · intro j hj
    by_cases h : outerIndex j
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (restored_copy u p hp).trans (rawSaved _ hp)
    · have nsave : ¬ savedIndex j := fun e => hj (.inr ⟨.inl e,h⟩)
      have nraw : ¬ oracleIndex bracket S j := fun e => e.elim (fun e => hj (.inl e)) (fun e => hj (.inr ⟨.inr e,h⟩))
      exact (restoreIndex _ h).trans ((hf.index_eq _ nraw).trans (save.frame.index_eq _ nsave))

end EF1FPO.StronglyPolynomial.StrictCallFrame
