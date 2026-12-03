import EF1FPO.StronglyPolynomial.ReplayLayout
import EF1FPO.StronglyPolynomial.ReplayRewire

/-! Restore dense replay links, then install the endpoints of the two traversals. -/

set_option autoImplicit false
namespace EF1FPO.V5ReplayPairRAM.TrialReplay.Layout

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5NativeSearchSetup (layout primitive dir hdr head factor indexWritten)
open V5TightPathsRAM (Values)
open V5TightPathsRAM.TrialExtraction (EndSources endFragment)
open EF1FPO.StronglyPolynomial

structure Cold (n D F : ℕ) (m : Mem) : Prop where
  rewire : ReplayRewire.Entry D n F m
  forest : m.index 604 = forest n D F
  wires : m.index 606 = edges n D F
  factors : m.index 610 = F
  ends : EndSources (tape n D F) m

theorem rewire_state (n D F W : ℕ) (m : Mem) (cold : Cold n D F m)
    (separate : (layout D).a+D ≤ F) (safe : Safe W m) :
    ∃ t, (ReplayRewire.fragment.seq endFragment).Run (fun q : ℚ => ratBits q ≤ W) m (ReplayRewire.clock D n+3) t ∧
      PortsAt n D F t ∧ Linked n D F t ∧ ReplayRewire.Ready D n F t ∧
      (∀ i, i ≠ 310 → i ≠ 311 → t.data i = m.data i) ∧
      (∀ i < 141, i ≠ 0 → i ≠ 4 → i ≠ 6 → i ≠ 84 → t.index i = m.index i) ∧
      ∀ i, ¬ indexWritten D n F i → i ≠ 273 → i ≠ 274 → i ≠ 279 → t.index i = m.index i := by
  obtain ⟨u,rewire,out,data,low,high⟩ := ReplayRewire.fragment_correct D n F W m safe separate cold.rewire
  have wide : 1024 ≤ (layout D).a := Nat.le_add_right _ _
  have highF : 1024 ≤ F := by omega
  have mid (j : ℕ) (lo : 232≤j) (hi : j<1024) : u.index j = m.index j := by
    apply high
    unfold indexWritten
    omega
  have uEnds : EndSources (tape n D F) u :=
    ⟨(mid 660 (by decide) (by decide)).trans cold.ends.1,
      (mid 662 (by decide) (by decide)).trans cold.ends.2.1,
      (mid 664 (by decide) (by decide)).trans cold.ends.2.2⟩
  obtain ⟨t,ends,dt,prim,dirs,keep⟩ := V5TightPathsRAM.TrialExtraction.restore_ends
    (tape n D F) u rewire.safe_end uEnds
  have postHigh (j : ℕ) (lo : 232≤j) (hi : j<1024) (h1 : j≠273) (h2 : j≠274) (h3 : j≠279) :
      t.index j = m.index j := (keep j h1 h2 h3).trans (mid j lo hi)
  have postLow (i : ℕ) (hi : i < 141) (h0 : i ≠ 0) (h4 : i ≠ 4) (h6 : i ≠ 6) (h84 : i ≠ 84) :
      t.index i = m.index i :=
    (keep _ (by omega) (by omega) (by omega)).trans (low _ hi h0 h4 h6 h84)
  have holder (a : ℕ) (h : 1024 ≤ a) : t.index a = u.index a :=
    keep _ (by omega) (by omega) (by omega)
  have primHigh (i : ℕ) : 1024 ≤ primitive F D+i := by unfold primitive; omega
  have rawHigh (i : ℕ) : 1024 ≤ factor F i := by unfold factor; omega
  have dirHigh (b : Bool) (i : ℕ) : 1024 ≤ dir F D n b+i := by unfold dir; omega
  have hdrHigh (b : Bool) (i : ℕ) : 1024 ≤ hdr F D n b i := by unfold hdr; omega
  have coefHigh (i : ℕ) : 1024 ≤ (layout D).a+i := by omega
  have addr : ReplayRewire.Ready D n F t := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      exact (holder _ (primHigh i)).trans (out.names i hi)
    · intro i hi
      exact (holder _ (rawHigh i)).trans (out.signedHop i hi)
    · intro i hi
      exact (holder _ (coefHigh i)).trans (out.centerHop i hi)
    · intro b i hi
      exact (holder _ (dirHigh b i)).trans (out.directory b i hi)
    · intro b i hi
      exact (holder _ (hdrHigh b i)).trans (out.heads b i hi)
    · intro b i hi
      exact (holder _ ((hdrHigh b i).trans (Nat.le_succ _))).trans (out.empty b i hi)
    · exact (congrFun dt 310).trans out.latch
    · exact (congrFun dt 311).trans out.zero
  have fixed (j : ℕ) (lo : 604≤j) (hi : j≤666) : t.index j = m.index j :=
    postHigh j (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports : PortsAt n D F t := by
    refine ⟨⟨(postLow 76 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cold.rewire.count,
      (postHigh 320 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cold.rewire.dim⟩,
      ⟨(fixed 604 (by decide) (by decide)).trans cold.forest,(fixed 606 (by decide) (by decide)).trans cold.wires⟩,
      ⟨(fixed 610 (by decide) (by decide)).trans cold.factors,(fixed 612 (by decide) (by decide)).trans cold.rewire.left,
        (fixed 614 (by decide) (by decide)).trans cold.rewire.right,(fixed 666 (by decide) (by decide)).trans cold.rewire.names⟩,
      ⟨prim,dirs false,dirs true⟩⟩
  exact ⟨t,rewire.seq ends,ports,⟨fun i => addr.names i.val i.isLt,
      fun b i => addr.directory b i.val i.isLt,fun b i => addr.heads b i.val i.isLt⟩,addr,
    (fun i h310 h311 => (congrFun dt i).trans (data _ h310 h311)),postLow,
    fun i hi h273 h274 h279 => (keep _ h273 h274 h279).trans (high _ hi)⟩

theorem rewire_ready (n D F B W : ℕ) (m : Mem) (cold : Cold n D F m)
    (separate : (layout D).a+D ≤ F) (safe : Safe W m)
    (vhigh : 340 ≤ m.index 74) (chigh : 340 ≤ m.index 82) (wide : V5TightPathsRAM.width B ≤ W) :
    ∃ t, (ReplayRewire.fragment.seq endFragment).Run (fun q : ℚ => ratBits q ≤ W) m (ReplayRewire.clock D n+3) t ∧
      PortsAt n D F t ∧ Linked n D F t ∧ V5TightPathsRAM.Reader.Ready t (tape n D F) B W ∧
      ReplayRewire.Ready D n F t ∧
      (∀ i, i ≠ 310 → i ≠ 311 → t.data i = m.data i) ∧
      (∀ i < 141, i ≠ 0 → i ≠ 4 → i ≠ 6 → i ≠ 84 → t.index i = m.index i) ∧
      ∀ i, ¬ indexWritten D n F i → i ≠ 273 → i ≠ 274 → i ≠ 279 → t.index i = m.index i := by
  obtain ⟨t,run,ports,link,pre,data,low,high⟩ := rewire_state n D F W m cold separate safe
  have atA : 1024 ≤ (layout D).a := Nat.le_add_right _ _
  have large : 1024 ≤ F := by omega
  have addr74 : t.index 74 = m.index 74 := low 74 (by decide) (by decide) (by decide) (by decide) (by decide)
  have addr82 : t.index 82 = m.index 82 := low 82 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ready := reader_ready n D F B W t large ports link (addr74.symm ▸ vhigh) (addr82.symm ▸ chigh) wide
  exact ⟨t,run,ports,link,ready,pre,data,low,high⟩

end EF1FPO.V5ReplayPairRAM.TrialReplay.Layout
