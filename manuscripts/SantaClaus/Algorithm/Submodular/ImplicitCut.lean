import SantaClaus.Algorithm.Submodular.PathWords
import SantaClaus.Algorithm.Submodular.AttemptWords

/-! Exact bounded writer for the current attempt's minimizing implicit cut. -/
noncomputable section
open scoped Classical

namespace SantaClaus.Submodular.ImplicitCut

open ExchangeTree.Writer
open SantaClaus.Oracle

private def firstField (s : SMExchangeInput) (i : Agent s) (g : Good s) :
    ExchangeTree.Layout.Field s.projection :=
  .inr (.inr (.inl (0, i, g)))

private theorem firstField_rank (s : SMExchangeInput) (i : Agent s) (g : Good s) :
    (ExchangeTree.Layout.fieldIndex s.projection (firstField s i g)).val =
      2 + (2 * s.projection.I.n + (g.val + s.projection.I.m * i.val)) := by
  change 2 + (2 * s.projection.I.n + ((g.val + s.projection.I.m * i.val) +
    (s.projection.I.n * s.projection.I.m) * 0)) = _
  simp

private theorem mass_rank (s : SMExchangeInput) (u : FlowNode s) :
    (Layout.cutColumn s u (.inl (.inl ()))).val =
      ExchangeTree.Layout.width s.projection * ExchangeTree.Layout.number s.projection u.val := by
  change (finSumFinEquiv (.inl (ExchangeTree.Layout.column s.projection (u, .inl 0))) :
    Fin (Layout.cols s)).val = _
  rw [finSumFinEquiv_apply_left]
  change (finProdFinEquiv (ExchangeTree.Layout.numbering s.projection s.projection.h u,
    ExchangeTree.Layout.fieldIndex s.projection (.inl 0))).val = _
  rw [finProdFinEquiv_apply_val, ExchangeTree.Layout.numbering_val]
  exact Nat.zero_add _

private theorem first_rank (s : SMExchangeInput) (u : FlowNode s) (i : Agent s) (g : Good s) :
    (Layout.cutColumn s u (.inl (.inr (i, g)))).val =
      2 + (2 * s.projection.I.n + (g.val + s.projection.I.m * i.val)) +
        ExchangeTree.Layout.width s.projection * ExchangeTree.Layout.number s.projection u.val := by
  change (finSumFinEquiv (.inl (ExchangeTree.Layout.column s.projection (u, firstField s i g))) :
    Fin (Layout.cols s)).val = _
  rw [finSumFinEquiv_apply_left]
  change (finProdFinEquiv (ExchangeTree.Layout.numbering s.projection s.projection.h u,
    ExchangeTree.Layout.fieldIndex s.projection (firstField s i g))).val = _
  rw [finProdFinEquiv_apply_val, ExchangeTree.Layout.numbering_val, firstField_rank]

private theorem budget_rank (s : SMExchangeInput) (u : FlowNode s) (g : Good s) :
    (Layout.cutColumn s u (.inr g)).val =
      ExchangeTree.Layout.cols s.projection +
        (g.val + s.projection.I.m * ExchangeTree.Layout.number s.projection u.val) := by
  change (Layout.budgetColumn s u g).val = _
  rw [Layout.budgetColumn, Fin.val_natAdd, finProdFinEquiv_apply_val,
    ExchangeTree.Layout.numbering_val]

structure Tape (α : Type) (e : α → Word) (s : α → SMExchangeInput)
    (x : ∀ a, Layout.Point (s a)) (u : ∀ a, FlowNode (s a))
    (i : ∀ a, Agent (s a)) (S : ∀ a, Finset (Good (s a))) : Prop where
  src : ExchangeTree.Writer.Source e (fun a => (s a).projection)
  point : ExchangeTree.Writer.W e (fun a => pointWord (x a))
  node : N e (fun a => ExchangeTree.Layout.number (s a).projection (u a).val)
  agent : N e (fun a => (i a).val)
  gains : ExchangeTree.Writer.W e (fun a => gainWord ((s a).valuation (i a)) (S a))

variable {α β : Type} {e : α → Word} {view : β → Word} {s : α → SMExchangeInput}
  {x : ∀ a, Layout.Point (s a)} {u : ∀ a, FlowNode (s a)}
  {i : ∀ a, Agent (s a)} {S : ∀ a, Finset (Good (s a))}

theorem Tape.pull (h : Tape α e s x u i S) (f : β → α)
    (hf : ExchangeTree.Writer.W view (fun b => e (f b))) :
    Tape β view (fun b => s (f b)) (fun b => x (f b)) (fun b => u (f b))
      (fun b => i (f b)) (fun b => S (f b)) :=
  ⟨ExchangeTree.Writer.W.pull h.src f hf, h.point.pull f hf, h.node.pull f hf,
    h.agent.pull f hf, h.gains.pull f hf⟩

private theorem read_base (h : Tape α e s x u i S) :
    Q e (fun a => (s a).valuation (i a) (S a)) :=
  (h.gains.field (N.const 0)).congr (fun a => by simp [gainWord, fieldAt_pack])

private theorem read_gain (h : Tape α e s x u i S)
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    Q e (fun a => ((s a).valuation (i a)).marginal (S a) (g a)) := by
  have htab : ExchangeTree.Writer.W e (fun a =>
      tab fun j => ratBits (((s a).valuation (i a)).marginal (S a) j)) :=
    (h.gains.field (N.const 1)).congr (fun a => by simp [gainWord, fieldAt_pack])
  exact (htab.field hg).congr (fun a => fieldAt_tab _ (g a))

private theorem read_small (h : Tape α e s x u i S)
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    P e (fun a => g a ∈ (s a).small (i a)) := by
  refine (((Q.const 0).lt (h.src.value h.agent hg)).and (h.src.large h.agent hg).not).congr ?_
  intro a
  simp [SMExchangeInput.small, SMExchangeInput.delta, ExchangeTree.loss]

private theorem gain_bounds (a : α) (g : Good (s a)) :
    0 ≤ ((s a).valuation (i a)).marginal (S a) g ∧
      ((s a).valuation (i a)).marginal (S a) g ≤ 1 :=
  ⟨((s a).valuation (i a)).marginal_nonneg (S a) g,
    (((s a).valuation (i a)).marginal_le_singleton (S a) g).trans (min_le_left _ _)⟩


private theorem read_firstFlow (h : Tape α e s x u i S)
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    Q e (fun a => firstFlow (Layout.readFlow (s a) (x a)) (u a).val (g a)) := by
  let n := fun a => (s a).projection.I.n
  let ht := h.pull Sigma.fst (ask_outer e n)
  let hz := hg.pull Sigma.fst (ask_outer e n)
  have hp : N (ask e n) (fun z : Index n =>
      (ExchangeTree.Layout.fieldIndex (s z.1).projection (firstField (s z.1) z.2 (g z.1))).val) := by
    refine ((N.const 2).add (((N.const 2).mul ht.src.agents).add
      (hz.add (ht.src.goods.mul (ask_inner e n))))).congr ?_
    intro z
    exact (firstField_rank (s z.1) z.2 (g z.1)).symm
  exact Q.sum h.src.agents (fun a j =>
    ((Layout.readFlow (s a) (x a)).flow (u a).val).first j (g a))
    (read_path_field ht.src ht.point ht.node (fun z => firstField (s z.1) z.2 (g z.1)) hp)

private theorem read_up_base (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m) :
    Q e (fun a => up (s a).projection.I.m ((s a).valuation (i a) (S a))) :=
  AttemptWords.rounded h.src.goods (read_base h) hm
    (fun a => ⟨((s a).valuation (i a)).nonneg (S a), min_le_left _ _⟩)

private theorem read_up_gain (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    Q e (fun a => up (s a).projection.I.m (((s a).valuation (i a)).marginal (S a) (g a))) :=
  AttemptWords.rounded h.src.goods (read_gain h g hg) hm (fun a => gain_bounds a (g a))

private abbrev currentCut (hi : ∀ a, (u a).val.head? = some (i a))
    (hS : ∀ a, S a ⊆ (s a).small (i a)) (a : α) : CutId (s a) :=
  attemptCut (Layout.readFlow (s a) (x a)) (u a) (i a) (hi a) (S a) (hS a)

private theorem read_marginal_goods (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a))
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    P e (fun a => g a ∈ (currentCut (x := x) hi hS a).marginalGoods) := by
  have hp := AttemptWords.cheaperMarginal h.src.goods (read_firstFlow h g hg)
    (read_path_budget h.src h.point h.node g hg) (read_gain h g hg) hm
    (fun a => gain_bounds a (g a))
  exact ((read_small h g hg).and hp).congr (fun a => by simp [attemptCut])

private def term {s : SMExchangeInput} (k : CutId s)
    (j : Fin (Layout.cols s)) (tag : Layout.CutTag s) : ℚ :=
  if Layout.cutColumn s k.node tag = j then Layout.cutWeightZ s k tag else 0

private theorem read_mass_term (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a))
    (j : ∀ a, Fin (Layout.cols (s a))) (hj : N e (fun a => (j a).val)) :
    Q e (fun a => term (currentCut (x := x) hi hS a) (j a) (.inl (.inl ()))) := by
  have rank : N e (fun a => (Layout.cutColumn (s a) (u a) (.inl (.inl ()))).val) :=
    (h.src.width.mul h.node).congr (fun a => (mass_rank (s a) (u a)).symm)
  have test : P e (fun a => Layout.cutColumn (s a) (u a) (.inl (.inl ())) = j a) :=
    (rank.eq hj).congr (fun _ => Fin.val_inj)
  have value : Q e (fun a =>
      (Layout.cutWeightZ (s a) (currentCut (x := x) hi hS a) (.inl (.inl ())) : ℚ)) := by
    refine (((Q.const 64).mul h.src.goods.rat).sub
      (((Q.const 128).mul h.src.goods.rat).mul (read_up_base h hm))).congr ?_
    intro a
    rw [Layout.scaled_up]
    simp [Layout.cutWeightZ, attemptCut]
  exact test.choose value (Q.const 0)

private theorem read_first_term (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a))
    (j : ∀ a, Fin (Layout.cols (s a))) (hj : N e (fun a => (j a).val))
    (v : ∀ a, Agent (s a)) (hv : N e (fun a => (v a).val))
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    Q e (fun a => term (currentCut (x := x) hi hS a) (j a) (.inl (.inr (v a, g a)))) := by
  have rank : N e (fun a => (Layout.cutColumn (s a) (u a) (.inl (.inr (v a, g a)))).val) := by
    refine (((N.const 2).add (((N.const 2).mul h.src.agents).add
      (hg.add (h.src.goods.mul hv)))).add (h.src.width.mul h.node)).congr ?_
    intro a
    exact (first_rank (s a) (u a) (v a) (g a)).symm
  have test : P e (fun a => Layout.cutColumn (s a) (u a) (.inl (.inr (v a, g a))) = j a) :=
    (rank.eq hj).congr (fun _ => Fin.val_inj)
  have value : Q e (fun a =>
      (Layout.cutWeightZ (s a) (currentCut (x := x) hi hS a) (.inl (.inr (v a, g a))) : ℚ)) := by
    refine ((read_marginal_goods h hm hi hS g hg).choose ((Q.const 0).sub
      (((Q.const 128).mul h.src.goods.rat).mul (read_up_gain h hm g hg))) (Q.const 0)).congr ?_
    intro a
    rw [Layout.scaled_up]
    by_cases hg' : g a ∈ (currentCut (x := x) hi hS a).marginalGoods
    · simp [Layout.cutWeightZ, attemptCut]
    · simp [Layout.cutWeightZ, hg']
  exact test.choose value (Q.const 0)

private theorem read_budget_term (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a))
    (j : ∀ a, Fin (Layout.cols (s a))) (hj : N e (fun a => (j a).val))
    (g : ∀ a, Good (s a)) (hg : N e (fun a => (g a).val)) :
    Q e (fun a => term (currentCut (x := x) hi hS a) (j a) (.inr (g a))) := by
  have rank : N e (fun a => (Layout.cutColumn (s a) (u a) (.inr (g a))).val) :=
    ((h.src.count.mul h.src.width).add (hg.add (h.src.goods.mul h.node))).congr
      (fun a => (budget_rank (s a) (u a) (g a)).symm)
  have test : P e (fun a => Layout.cutColumn (s a) (u a) (.inr (g a)) = j a) :=
    (rank.eq hj).congr (fun _ => Fin.val_inj)
  have member : P e (fun a => g a ∈ (s a).small (i a) \
      (currentCut (x := x) hi hS a).marginalGoods) :=
    ((read_small h g hg).and (read_marginal_goods h hm hi hS g hg).not).congr
      (fun _ => Finset.mem_sdiff.symm)
  have value : Q e (fun a =>
      (Layout.cutWeightZ (s a) (currentCut (x := x) hi hS a) (.inr (g a)) : ℚ)) := by
    refine (member.choose ((Q.const (-128)).mul h.src.goods.rat) (Q.const 0)).congr ?_
    intro a
    by_cases hg' : g a ∈ (s a).small (i a) \ (currentCut (x := x) hi hS a).marginalGoods <;>
      simp [Layout.cutWeightZ, attemptCut]
  exact test.choose value (Q.const 0)

private theorem read_coefficient (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a))
    (j : ∀ a, Fin (Layout.cols (s a))) (hj : N e (fun a => (j a).val)) :
    Q e (fun a => ((Layout.writeCut (s a) (currentCut (x := x) hi hS a)).coeff (j a) : ℚ)) := by
  let n := fun a => (s a).projection.I.n
  let m := fun a => (s a).projection.I.m
  let atAgent := ask_outer e n
  let ht := h.pull Sigma.fst atAgent
  have firstPart : Q e (fun a => ∑ v : Agent (s a), ∑ g : Good (s a),
      term (currentCut (x := x) hi hS a) (j a) (.inl (.inr (v, g)))) := by
    refine Q.sum h.src.agents (fun a v => ∑ g : Good (s a),
      term (currentCut (x := x) hi hS a) (j a) (.inl (.inr (v, g)))) ?_
    let mg := fun z : Index n => m z.1
    let atGood := ask_outer (ask e n) mg
    refine Q.sum ht.src.goods (fun z : Index n => fun g : Fin (mg z) =>
      term (currentCut (x := x) hi hS z.1) (j z.1) (.inl (.inr (z.2, g)))) ?_
    exact read_first_term (ht.pull Sigma.fst atGood) (fun z => hm z.1.1)
      (fun z => hi z.1.1) (fun z => hS z.1.1) (fun z => j z.1.1)
      ((hj.pull Sigma.fst atAgent).pull Sigma.fst atGood) (fun z => z.1.2)
      ((ask_inner e n).pull Sigma.fst atGood) (fun z => z.2) (ask_inner (ask e n) mg)
  have budgetPart : Q e (fun a => ∑ g : Good (s a),
      term (currentCut (x := x) hi hS a) (j a) (.inr g)) := by
    let atGood := ask_outer e m
    exact Q.sum h.src.goods (fun a g => term (currentCut (x := x) hi hS a) (j a) (.inr g))
      (read_budget_term (h.pull Sigma.fst atGood) (fun z => hm z.1)
        (fun z => hi z.1) (fun z => hS z.1) (fun z => j z.1) (hj.pull Sigma.fst atGood)
        (fun z => z.2) (ask_inner e m))
  refine (((read_mass_term h hm hi hS j hj).add firstPart).add budgetPart).congr ?_
  intro a
  rw [Layout.writeCut_coeff, Int.cast_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit),
    term, Int.cast_ite, Int.cast_zero]

-- uses: Layout.writeCut_coeff Layout.writeCut_rhs AttemptWords.rounded AttemptWords.cheaperMarginal
theorem Tape.row (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a)) :
    ExchangeTree.Writer.W e (fun a =>
      rowWord (Layout.writeCut (s a) (attemptCut (Layout.readFlow (s a) (x a))
        (u a) (i a) (hi a) (S a) (hS a)))) := by
  let d := fun a => Layout.cols (s a)
  let f := fun a j => ratBits ((Layout.writeCut (s a) (currentCut (x := x) hi hS a)).coeff j : ℚ)
  have hd : N e d := (h.src.count.mul h.src.width).add (h.src.count.mul h.src.goods)
  have coeff : ExchangeTree.Writer.W e (fun a => tab (f a)) :=
    ExchangeTree.Writer.W.table hd f
      (read_coefficient (h.pull Sigma.fst (ask_outer e d)) (fun z => hm z.1)
        (fun z => hi z.1) (fun z => hS z.1) (fun z => z.2) (ask_inner e d))
  refine (coeff.pair (Q.const 0)).congr (fun a => ?_)
  simp [f, rowWord, pointWord, Layout.writeCut_rhs]


theorem Tape.violated (h : Tape α e s x u i S)
    (hm : ∀ a, 0 < (s a).projection.I.m)
    (hi : ∀ a, (u a).val.head? = some (i a)) (hS : ∀ a, S a ⊆ (s a).small (i a)) :
    P e (fun a =>
      (Layout.writeCut (s a) (attemptCut (Layout.readFlow (s a) (x a))
        (u a) (i a) (hi a) (S a) (hS a))).Violated (x a)) := by
  let d := fun a => Layout.cols (s a)
  let p := ask_outer e d
  let atIndex := ask_inner e d
  have hd : N e d := (h.src.count.mul h.src.width).add (h.src.count.mul h.src.goods)
  have hPoint : Q (ask e d) (fun z : Index d => x z.1 z.2) :=
    ((h.point.pull Sigma.fst p).field atIndex).congr
      (fun z => by simp [pointWord, fieldAt_tab])
  have hCoeff := read_coefficient (h.pull Sigma.fst p) (fun z => hm z.1)
    (fun z => hi z.1) (fun z => hS z.1) (fun z => z.2) atIndex
  have hValue := Q.sum hd (fun a j =>
    ((Layout.writeCut (s a) (currentCut (x := x) hi hS a)).coeff j : ℚ) * x a j)
    (hCoeff.mul hPoint)
  exact ((Q.const 0).lt hValue).congr fun a => by
    simp only [ShortRow.Violated, ShortRow.value, Layout.writeCut_rhs, Int.cast_zero]
    rfl

def packet (s : SMExchangeInput) (x : Layout.Point s) (u : FlowNode s)
    (i : Agent s) (S : Finset (Good s)) : Word :=
  pack [ExchangeTree.Writer.input s.projection, pointWord x,
    natBits (ExchangeTree.Layout.number s.projection u.val), natBits i.val, setBitsSC S,
    gainWord (s.valuation i) S]

theorem Tape.ofPacket :
    Tape α (fun a => packet (s a) (x a) (u a) (i a) (S a)) s x u i S := by
  let enc := fun a => packet (s a) (x a) (u a) (i a) (S a)
  have hw := ExchangeTree.Writer.W.self enc
  have src : ExchangeTree.Writer.Source enc (fun a => (s a).projection) :=
    (hw.field (N.const 0)).congr (fun a => by simp [enc, packet, fieldAt_pack])
  refine ⟨src, (hw.field (N.const 1)).congr (fun a => by simp [enc, packet, fieldAt_pack]),
    ?_, ?_, (hw.field (N.const 5)).congr (fun a => by simp [enc, packet, fieldAt_pack])⟩
  · refine ((hw.field (N.const 2)).decode src.count).congr fun a => ?_
    have hn : ExchangeTree.Layout.number (s a).projection (u a).val ≤
        ExchangeTree.Layout.count (s a).projection.I.n (s a).projection.h := by
      rw [← ExchangeTree.Layout.numbering_val (s a).projection (s a).projection.h (u a)]
      exact ((ExchangeTree.Layout.numbering (s a).projection (s a).projection.h (u a)).isLt).le
    simpa [enc, packet, fieldAt_pack] using cappedNat_bits hn
  · refine ((hw.field (N.const 3)).decode src.agents).congr fun a => ?_
    simpa [enc, packet, fieldAt_pack] using cappedNat_bits (i a).isLt.le

end SantaClaus.Submodular.ImplicitCut
