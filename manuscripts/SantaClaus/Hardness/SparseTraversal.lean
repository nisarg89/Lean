import SantaClaus.Hardness.SparsePacket
import SantaClaus.Hardness.SparseTrace
import SantaClaus.Hardness.SparseStorage
import OAI.Computability.MultitapeWeakETH.Sparsification

/-! The bounded computation returns a usable SAT packet precisely after the final visit. -/
noncomputable section
namespace SantaClaus.Sparse
open OAI.Algorithms.SubexponentialSAT
open SqrtLogSpace.DisjointReuse SparseDFSRefinement

-- uses: leafPacket_eq threshold_pos complete_front active storage clipped_exact
theorem packet_history (q : ℕ) {v : ℕ} (F : RawCNF v) (hw : ∀ c ∈ F, c.length ≤ 3) :
    let m := threshold (budget q v)
    let G := ExecCNF.normalize SAT.Literal.negate F
    ∃ (k : ℕ) (out : List (RawCNF v)), frontReady m [] out ∧
      Transitions 3 m k (front [⟨G,0⟩] []) (front [] out) ∧
      ∀ j : ℕ, leafPacket q (satBits (present F)) j =
        if j < v then [] else if j < k then [] else leafWords out := by
  let m := threshold (budget q v)
  let G := ExecCNF.normalize SAT.Literal.negate F
  let p : List (Node v) := [⟨G,0⟩]
  have hm : 2 ≤ m := threshold_pos _
  have hv : Valid 3 G := Valid.normalize F hw
  have hr : frontReady m p [] := by
    constructor
    · intro a ha
      have he : a = ⟨G,0⟩ := List.mem_singleton.mp ha
      exact he.symm ▸ hv
    · simp
  obtain ⟨k,out,hout,hpath,hresult⟩ := complete_front hm hr
  refine ⟨k,out,hout,hpath,?_⟩
  intro j
  rw [leafPacket_eq]
  by_cases hj : j < v
  · simp only [hj, ite_true]
  have short (i : ℕ) (hi : i ≤ j) : ((turn m)^[i] (memory p [])).length ≤ space j := by
    obtain ⟨r,l,hr',hn,he⟩ := active hm hr i
    rw [he]
    apply storage r l (le_of_not_gt hj) hr'.1 (fun a ha => (hr'.2 a ha).1)
    simp only [p,List.length_cons,List.length_nil] at hn
    omega
  simp only [hj, ite_false]
  change close (natBits v) ((clipped (turn m) (space j))^[j] (memory p [])) = _
  rw [clipped_exact _ _ _ _ short]
  exact hresult j

-- uses: leafPacket_fp packet_history leaf_size leaf_count width_set normalized_count present_toRaw toRaw_width
theorem traversal : Traversal := by
  obtain ⟨K,hK⟩ := OAI.Computability.MultitapeWeakETH.disjoint_sparsification_bounds
  refine ⟨2*K, fun q => ⟨leafPacket q,leafPacket_fp q,?_⟩⟩
  intro v cs hw j
  let s := budget q v
  have hs : 0 < s := Nat.pow_pos (by decide)
  let F := toRaw cs
  let G := ExecCNF.normalize SAT.Literal.negate F
  have hG : Valid 3 G := Valid.normalize F (toRaw_width hw)
  obtain ⟨k,out,hout,hpath,he⟩ := packet_history q F (toRaw_width hw)
  have hcount : (out.map rawCount).sum = rawCount G :=
    Transitions.finished_count (F := G) hpath
  dsimp only
  rw [← present_toRaw cs, he j]
  constructor
  · intro h
    refine ⟨out.map present, ?_, ?_, ?_⟩
    · split_ifs at h ⊢ <;> first | rfl | exact (h rfl).elim
    · rw [normalized_count, ← leaf_count, hcount]
    · intro u hu
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha,ht⟩ := hout.2 A hA
      have ho := (hK s hs).1 _ (width_set A ha.width) ht
      apply (leaf_size A ha.clause_nodup ha.width ho).trans
      change v + 4 * (v * (4 * K^2 * s^4)) + 1 ≤ v + 8*(2*K)^2*s^4*v + 1
      ring_nf
      omega
  · intro hv hj
    have hk := (hK s hs).2 hG hpath
    have hk' : k ≤ j := by
      apply Nat.cast_le (α := ℝ) |>.mp
      apply hk.trans
      apply le_trans _ hj
      change ((24*K*s^2*v + 1 : ℕ) : ℝ)^2 * (2:ℝ)^((v:ℝ)/s) ≤
        ((24*(2*K)*s^2*v + 1 : ℕ) : ℝ)^2 * (2:ℝ)^((v:ℝ)/s)
      gcongr
      omega
    simp only [not_lt_of_ge hv, not_lt_of_ge hk', ite_false, leafWords, ne_eq,
      List.cons_ne_nil, not_false_eq_true]

end SantaClaus.Sparse
