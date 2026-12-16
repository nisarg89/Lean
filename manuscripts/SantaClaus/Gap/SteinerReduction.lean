import SantaClaus.Gap.SteinerRows
import SantaClaus.Gap.FieldCaps
import SantaClaus.Gap.RawArithmetic
import SantaClaus.Gap.Finalize
import SantaClaus.Applications.SubdivisionWriter

/-! Exact unit-cost reduction from short-code field access. -/
noncomputable section
namespace SantaClaus
open QueryNetwork Complexity
open scoped Classical

variable (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383)

def steinerWord (r : RawFields) : Word :=
  let q := r.rowData e u
  if q.graph.valid then
    pack [q.graph.output q.fee, natBits q.stages, natBits r.length,
      natBits ((q.graph.count+1)*(q.digits*q.digits))]
  else []

variable {e u}

-- uses: rowData_fp graph_fp fee_fp LayerGraph.output_fp count_fp valid_fp
theorem steinerWord_fp {d : Word → RawFields} (h : RawFields.Computable e d)
    (a : CodeFieldˣ ≃ Fin 16383) :
    (fun w => steinerWord e a (d w)) ∈ FP := by
  have q := (h.rowData_fp a).1
  have g := q.graph_fp
  have f : LayerGraph.FeeFP (fun w => ((d w).rowData e a).fee) := by
    intro z i hz hi
    exact q.fee_fp hz hi
  have out := LayerGraph.output_fp (f := fun w => ((d w).rowData e a).fee) g @f
  have size := ((LayerGraph.count_fp g).add (UnaryFn.const 1)).mul (q.digits.mul q.digits)
  have raw := Cobham.appendFn_mem_FP (frame_fp out)
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP q.stages))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP h.length)) (frame_fp (bits_mem_FP size))))
  have check := g.valid_fp.ite_mem_FP raw (constFn_mem_FP [])
  simpa only [steinerWord,natBits,pack,List.flatMap_cons,List.flatMap_nil,List.append_nil] using check

attribute [local instance] QueryNetwork.vertexFinite

-- uses: count_exact output_exact graph_valid graph_edge graph_terminal graph_root fee_exact
theorem steinerWord_exact {r : RawFields} {p : CodePair} {J s L : ℕ} [NeZero J]
    {G : QueryNetwork p J s L} (hr : r.Fits G e u)
    (q : (r.rowData e u).Fits G e u) (hd : 1 < G.D) (ok : G.accessible) :
    ∃ (M : ℕ) (label : (G.priced ok).Vertex ≃ Fin M),
      steinerWord e u r = pack [dstBits ((G.priced ok).unitInput label), natBits J,
        natBits p.r, natBits ((G.edgeCount+1)*G.D^(2*J))] := by
  let Q := r.rowData e u
  let E := G.priced ok
  have he : ∀ x y, Q.graph.edge (q.labels x) (q.labels y) ↔ E.edge x y :=
    RowData.graph_edge q
  have hc : Q.graph.count = G.edgeCount := LayerGraph.count_exact he
  have cost : ∀ a : E.Arc, E.cost a = (Q.graph.count+1) * Q.fee (q.labels a.val.2) := by
    intro a
    rw [hc,RowData.fee_exact q hd]
    rfl
  obtain ⟨label, word⟩ := LayerGraph.output_exact he cost (RowData.graph_root q)
    (RowData.graph_terminal q)
  refine ⟨_,label,?_⟩
  have hs : Q.digits*Q.digits = G.D^(2*J) := by
    rw [q.t, dsize,← pow_add, two_mul]
  have val := (RowData.graph_valid q).mpr ok
  simp only [steinerWord, ite_eq_left val]
  rw [word,hc,hs,q.j,hr.length]

-- uses: suppliesFields steinerWord_fp steinerWord_exact renderTime rowData_exact fieldTokenBound steinerBudgetOutput graph_valid unreachableReject
theorem steinerOfFields (input : ReadsPadded true) :
    ∃ (c C : ℝ) (P : Machine), 0 < c ∧ 0 < C ∧
      ∀ x : GapSource, GapValid x → x.d = 3 → x.K ^ 2 ≤ x.H →
      let time := (2 : ℝ) ^ (C * x.H)
      (¬gapYes x ∧ Runs P (gapBits x) [] time) ∨
      ∃ (g : DSTInput) (J r Λ : ℕ), SteinerGapOutput x g J r Λ c C ∧
        Runs P (gapBits x) (pack [dstBits g, natBits J, natBits r, natBits Λ]) time := by
  obtain ⟨e,u,d,M,B,hd,hB,gen⟩ := suppliesFields input
  obtain ⟨N,C,k,emit⟩ := runs_of_fp (steinerWord_fp hd u)
  obtain ⟨K,hK,clock⟩ := renderTime hB C k
  refine ⟨1,K,compose M N,by norm_num,lt_of_lt_of_le (by norm_num) hK,?_⟩
  intro x hx h₃ hh
  have dom : FieldDomain true x := ⟨h₃,hh⟩
  obtain ⟨p,J,s,L,G,w,hJ,hb,hp,he,hr,hm⟩ := gen x hx dom
  let : NeZero J := hJ
  have b : ShortBudget G x.K x.H := hb
  have hD := (fieldTokenBound G hx dom hb).2
  have q := (RawFields.rowData_exact hr hD).1
  have run := clock hx.2.1 hm (emit w)
  by_cases ok : G.accessible
  · obtain ⟨n,label,out⟩ := steinerWord_exact hr q hD ok
    rw [out] at run
    exact Or.inr ⟨_, J, p.r, _, steinerBudgetOutput G b hp ok he label hK, run⟩
  · have invalid := mt (RowData.graph_valid q).mp ok
    have out : steinerWord e u (d w) = [] := by
      simp only [steinerWord,ite_eq_right invalid]
    rw [out] at run
    exact Or.inl ⟨mt he.mp (G.unreachableReject hp ok), run⟩

end SantaClaus
