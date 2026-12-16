import SantaClaus.Algorithm.WalkAccess

/-! Run a bounded number of deterministic steps in the fractional subgraph. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

variable {C : ∀ a, RootCycle (d a) (D a) (x a)} {k : α → ℕ}

def walkCode {s : ExchangeInput} {D : ℤ} {x : RootEdge s → ℤ}
    (C : RootCycle s D x) (k : ℕ) : Word :=
  pack [natBits (vertexRank s (C.point k)),natBits (arcRank s (C.prev k))]

theorem walkCode_size {s : ExchangeInput} {D : ℤ} {x : RootEdge s → ℤ}
    (C : RootCycle s D x) (k : ℕ) :
    (walkCode C k).length ≤ 2 * (vertexSize s + rootSize s) + 2 := by
  have h (j : ℕ) : (natBits j).length ≤ j :=
    (Nat.size_eq_bits_len j).le.trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hv := (h (vertexRank _ (C.point k))).trans (vertexIndex _ (C.point k)).isLt.le
  have he := (h (arcRank _ (C.prev k))).trans (rootIndex _ (C.prev k)).isLt.le
  simp only [walkCode,pack,List.flatMap_cons,List.flatMap_nil,frame,
    List.length_append,List.length_nil,List.length_cons,List.length_replicate]
  omega

theorem walk_decode (h : Writer.Source e d) (hw : W e fun a => walkCode (C a) (k a)) :
    (N e fun a => vertexRank _ ((C a).point (k a))) ∧
      (N e fun a => arcRank _ ((C a).prev (k a))) := by
  constructor
  · refine ((hw.field (N.const 0)).decode (vertices h)).congr fun a => ?_
    rw [walkCode,fieldAt_pack _ _ (by simp)]
    exact cappedNat_bits (vertexIndex _ ((C a).point (k a))).isLt.le
  · refine ((hw.field (N.const 1)).decode (edges h)).congr fun a => ?_
    rw [walkCode,fieldAt_pack _ _ (by simp)]
    exact cappedNat_bits (rootIndex _ ((C a).prev (k a))).isLt.le

theorem Data.advance (h : Data e d D x) (hw : W e fun a => walkCode (C a) (k a)) :
    W e fun a => walkCode (C a) (k a + 1) := by
  obtain ⟨hv,hp⟩ := walk_decode (C := C) (k := k) h.src hw
  have ha := h.next (C := C) (k := k) hv hp
  have hu := read_src (r := fun a => (C a).arc (k a)) h.src ha
  have hv' := read_dst (r := fun a => (C a).arc (k a)) h.src ha
  have hn := (hu.eq hv).selectNat hv' hu
  refine (hn.bits.pair ha.bits).congr fun a => ?_
  rw [walkCode,(C a).next,(C a).edge]
  simp only [vertexRank_inj.eq_iff,rootNetwork]
  by_cases he : rootSource (d a) ((C a).arc (k a)) = (C a).point (k a) <;> simp [he]
set_option maxHeartbeats 900000 in
theorem Data.run (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a)) (hk : N e k) :
    W e fun a => walkCode (C a) (k a) := by
  have hv := vertices h.src
  have hr := edges h.src
  let v := fun a j => walkCode (C a) j
  refine Estimate.loop v hk (((N.const 2).mul (hv.add hr)).add (N.const 2))
    ?_ ?_ (fun a j _ => walkCode_size _ _)
  · have h₀ := h.seed C
    have ht := read_src (r := fun a => (C a).prev 0) h.src h₀
    exact (ht.bits.pair h₀.bits).congr fun a => by simp only [v,walkCode,(C a).initial]; rfl
  · let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
    have he : W enc (fun z => e z.1) :=
      ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
    have hw : W enc (fun z => v z.1 z.2) :=
      ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
    have hp := h.pull (fun z : α × ℕ => z.1) he
    with_reducible
      exact Data.advance (α := α × ℕ) (e := enc) (d := fun z => d z.1)
        (D := fun z => D z.1) (x := fun z => x z.1)
        (C := fun z => C z.1) (k := fun z => z.2) hp hw

theorem Data.position (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a))
    (hk : N e k) : N e fun a => vertexRank _ ((C a).point (k a)) := by
  exact (walk_decode (C := C) (k := k) h.src (h.run C hk)).1

theorem Data.arc (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a))
    (hk : N e k) : N e fun a => arcRank _ ((C a).arc (k a)) := by
  obtain ⟨hv,hp⟩ := walk_decode (C := C) (k := k) h.src (h.run C hk)
  exact h.next (C := C) (k := k) hv hp

end SantaClaus.RoundCode
