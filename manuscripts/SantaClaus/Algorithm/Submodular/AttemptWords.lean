import SantaClaus.Algorithm.Submodular.Attempt
import SantaClaus.Algorithm.RouteWords
import SantaClaus.Algorithm.Submodular.Activation
import SantaClaus.Algorithm.EstimateWords

/-! Bounded arithmetic readers for the local attempt and its exact grid cut. -/
noncomputable section

namespace SantaClaus.Submodular.AttemptWords

open scoped Classical
open ExchangeTree.Writer

variable {α : Type} {e : α → Word} {m : α → ℕ}
  {mass budget value : α → ℚ}

theorem probability (hm : N e m) (hMass : Q e mass) (hBudget : Q e budget)
    (hValue : Q e value) : Q e fun a =>
      if 0 < value a then mass a / (16 * (m a : ℚ)) * min 1 (budget a / value a) else 0 := by
  let ratio := hBudget.div hValue
  have hmin : Q e (fun a => min 1 (budget a / value a)) :=
    (((Q.const 1).le ratio).choose (Q.const 1) ratio).congr fun _ => (min_def _ _).symm
  exact ((Q.const 0).lt hValue).choose
    ((hMass.div ((Q.const 16).mul hm.rat)).mul hmin) (Q.const 0)

private theorem grid_count (k : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ k) :
    (((∑ j : Fin k, if (j.val : ℚ) < x then 1 else 0) : ℕ) : ℚ) = (⌈x⌉ : ℤ) := by
  let r := ⌈x⌉₊
  have hr : r ≤ k := Nat.ceil_le.mpr hx'
  have hc (j : ℕ) : (j : ℚ) < x ↔ j < r := by
    rw [← not_le, ← not_le (a := r), Nat.ceil_le]
  have hsum : (∑ j : Fin k, if (j.val : ℚ) < x then (1 : ℕ) else 0) = r := calc
    _ = ∑ j ∈ Finset.range k, if j < r then (1 : ℕ) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl (fun j _ => by simp only [hc])
    _ = r := by
      rw [← Finset.sum_filter]
      have he : (Finset.range k).filter (fun j => j < r) = Finset.range r := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [he]
      simp
  rw [hsum]
  have hn : ((⌈x⌉.toNat : ℕ) : ℚ) = (⌈x⌉ : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hx)
  apply le_antisymm
  · rw [← hn]
    have h : r ≤ ⌈x⌉.toNat := Nat.ceil_le.mpr (by rw [hn]; exact Int.le_ceil x)
    exact_mod_cast h
  · exact_mod_cast (Int.ceil_le.mpr (show x ≤ (r : ℚ) from Nat.le_ceil x))

theorem rounded (hm : N e m) (hValue : Q e value)
    (hmPos : ∀ a, 0 < m a) (hValueBounds : ∀ a, 0 ≤ value a ∧ value a ≤ 1) :
    Q e (fun a => up (m a) (value a)) := by
  let k := fun a => 64 * m a
  have hk : N e k := (N.const 64).mul hm
  have hScaled : Q e fun a => (k a : ℚ) * value a := hk.rat.mul hValue
  have htest : P (ask e k)
      (fun j : Index k => (j.2.val : ℚ) < (k j.1 : ℚ) * value j.1) :=
    (ask_inner e k).rat.lt (hScaled.pull Sigma.fst (ask_outer e k))
  have hCount := N.sum hk (fun a (j : Fin (k a)) =>
    if (j.val : ℚ) < (k a : ℚ) * value a then 1 else 0) htest.indicator
  refine (hCount.rat.div hk.rat).congr fun a => ?_
  have hk' : 0 < (k a : ℚ) := by
    have h := hmPos a
    dsimp [k]
    push_cast
    positivity
  have hc := grid_count (k a) ((k a : ℚ) * value a)
    (mul_nonneg hk'.le (hValueBounds a).1)
    (mul_le_of_le_one_right (by positivity) (hValueBounds a).2)
  rw [hc]
  simp [k, up]

theorem cheaperMarginal (hm : N e m) (hMass : Q e mass) (hBudget : Q e budget)
    (hValue : Q e value) (hmPos : ∀ a, 0 < m a) (hValueBounds : ∀ a, 0 ≤ value a ∧ value a ≤ 1) :
    P e (fun a => mass a * up (m a) (value a) ≤ budget a) := by
  exact (hMass.mul (rounded hm hValue hmPos hValueBounds)).le hBudget

def temporaryWord {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s)
    (i : Agent s) : Word :=
  pack [List.replicate (lossSC s.projection.I.n s.projection.h) false,
    List.replicate s.projection.I.m false, List.replicate (a.remaining u) false,
    ratBits (s.valuation i (a.setOfGoods u)), pack ((a.selected u).map (fun r => ratBits r.charge))]

private theorem ceil_loss (G : ℕ) : ((G + 511) / 512) = ⌈(G : ℚ) * sigma⌉₊ := by
  let j := (G + 511) / 512
  have h₀ : G ≤ 512 * j := by omega
  have h₁ : 512 * j < G + 512 := by omega
  have hq₀ : (G : ℚ) * sigma ≤ (j : ℚ) := by
    have h : (G : ℚ) ≤ 512 * (j : ℚ) := by exact_mod_cast h₀
    norm_num [sigma]
    linarith
  have hq₁ : (j : ℚ) < (G : ℚ) * sigma + 1 := by
    have h : 512 * (j : ℚ) < (G : ℚ) + 512 := by exact_mod_cast h₁
    norm_num [sigma]
    linarith
  have hceil := Nat.le_ceil ((G : ℚ) * sigma)
  have h : j < ⌈(G : ℚ) * sigma⌉₊ + 1 := by
    exact_mod_cast (hq₁.trans_le (add_le_add hceil le_rfl))
  exact le_antisymm (Nat.le_of_lt_succ h) (Nat.ceil_le.mpr hq₀)

theorem evalTemporary :
    ∃ f : Word → Word, f ∈ Complexity.FP ∧
      ∀ {s : SMExchangeInput} (a : ProcessState s) (u : FlowHistory s) (i : Agent s),
        f (temporaryWord a u i) = ratBits (temporary a u i) := by
  let X := Σ s : SMExchangeInput, ProcessState s × FlowHistory s × Agent s
  let e := fun a : X => temporaryWord a.2.1 a.2.2.1 a.2.2.2
  let G := fun a : X => lossSC a.1.projection.I.n a.1.projection.h
  let m := fun a : X => a.1.projection.I.m
  let remaining := fun a : X => a.2.1.remaining a.2.2.1
  let value := fun a : X => a.1.valuation a.2.2.2 (a.2.1.setOfGoods a.2.2.1)
  let charges := fun a : X => (a.2.1.selected a.2.2.1).map RecordedPath.charge
  have hWire : ExchangeTree.Writer.W e e := ⟨id,Complexity.id_mem_FP,fun _ => rfl⟩
  have hG : N e G := ((hWire.field (N.const 0)).length).congr fun a => by
    simp [e, temporaryWord, fieldAt_pack, G]
  have hm : N e m := ((hWire.field (N.const 1)).length).congr fun a => by
    simp [e, temporaryWord, fieldAt_pack, m]
  have hR : N e remaining := ((hWire.field (N.const 2)).length).congr fun a => by
    simp [e, temporaryWord, fieldAt_pack, remaining]
  have hV : Q e value := (hWire.field (N.const 3)).congr fun a => by
    simp [e, temporaryWord, fieldAt_pack, value]
  have hList : ExchangeTree.Writer.W e (fun a => pack ((charges a).map ratBits)) := (hWire.field (N.const 4)).congr fun a => by
    simp [e, temporaryWord, fieldAt_pack, charges, List.map_map, Function.comp_def]
  have hC : N e fun a => (charges a).length := by
    simpa only [List.length_map] using hList.size
  let n := fun a => (charges a).length
  have hRead : Q (ask e n) (fun j : Index n => (charges j.1).get j.2) := by
    have read := (hList.pull Sigma.fst (ask_outer e n)).field (ask_inner e n)
    refine read.congr fun j => ?_
    have hj : j.2.val < ((charges j.1).map ratBits).length := by simp [n]
    rw [fieldAt_pack _ _ hj, List.getElem_map]
    rfl
  have hPow2 := Estimate.two_power (((hG.add (N.const 511)).div (N.const 512)).congr
    fun a => ceil_loss (G a))
  have hRate := (Q.const 1).sub (hG.rat.div ((Q.const 128).mul hm.rat))
  have hPow : Q e (fun a => (1 - (G a : ℚ) / (128 * (m a : ℚ))) ^ remaining a) := (Estimate.product hR (fun a _ => 1 - (G a : ℚ) / (128 * (m a : ℚ)))
    (hRate.pull Sigma.fst (ask_outer e remaining))).congr fun a => by simp
  have hG' := hG.rat.pull Sigma.fst (ask_outer e n)
  have hFactors := (Q.const 1).sub ((hG'.mul hRead).div (Q.const 2))
  have hProd : Q e (fun a => ((charges a).map (fun q => 1 - (G a : ℚ) * q / 2)).prod) := by
    refine (Estimate.product hC (fun a j => 1 - (G a : ℚ) * (charges a).get j / 2)
      hFactors).congr fun a => ?_
    have h := congrArg (fun l : List ℚ => (l.map (fun q => 1 - (G a : ℚ) * q / 2)).prod)
      (List.ofFn_get (charges a))
    simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using h
  have h := ((Q.const sigma).le hV).choose (Q.const 0) ((hPow2.mul hPow).mul hProd)
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,fun {s} a u i => ?_⟩
  simpa only [X,e,G,m,remaining,value,charges,temporary,List.map_map,Function.comp_def] using
    he (⟨s,a,u,i⟩ : X)

private theorem capQuantity {k : α → ℚ} (h : Q e k) :
    Q e (fun a => min 1 (k a)) :=
  (((Q.const 1).le h).choose (Q.const 1) h).congr fun _ => (min_def _ _).symm

theorem capMarginals {T : α → ℚ} (hm : N e m) (hT : Q e T) (hpos : ∀ a, 0 < T a)
    (raw : ∀ a, SMValuation (m a)) (S : ∀ a, Finset (Fin (m a)))
    (hRaw : ExchangeTree.Writer.W e fun a => gainWord (raw a) (S a)) :
    ExchangeTree.Writer.W e fun a => gainWord ((raw a).capAt (T a) (hpos a)) (S a) := by
  have hBase : Q e (fun a => raw a (S a)) :=
    (hRaw.field (N.const 0)).congr fun a => by simp [gainWord, fieldAt_pack]
  have hTab : ExchangeTree.Writer.W e (fun a => tab (fun g => ratBits ((raw a).marginal (S a) g))) :=
    (hRaw.field (N.const 1)).congr fun a => by simp [gainWord, fieldAt_pack]
  have hGain : Q (ask e m) (fun j : Index m => (raw j.1).marginal (S j.1) j.2) :=
    ((hTab.pull Sigma.fst (ask_outer e m)).field (ask_inner e m)).congr fun j =>
      fieldAt_tab _ j.2
  have hExtension : Q (ask e m) (fun j : Index m => raw j.1 (insert j.2 (S j.1))) :=
    ((hBase.pull Sigma.fst (ask_outer e m)).add hGain).congr (fun j => by
      unfold SMValuation.marginal
      ring)
  have hCap : Q e (fun a => ((raw a).capAt (T a) (hpos a)) (S a)) :=
    capQuantity (hBase.div hT)
  have hCapExtension : Q (ask e m) (fun j : Index m =>
      ((raw j.1).capAt (T j.1) (hpos j.1)) (insert j.2 (S j.1))) :=
    capQuantity (hExtension.div (hT.pull Sigma.fst (ask_outer e m)))
  exact (show ExchangeTree.Writer.W e (fun a => ratBits (((raw a).capAt (T a) (hpos a)) (S a)))
      from hCap).pair
    (ExchangeTree.Writer.W.table hm (fun a g => ratBits (((raw a).capAt (T a) (hpos a)).marginal (S a) g))
      (hCapExtension.sub (hCap.pull Sigma.fst (ask_outer e m))))

end SantaClaus.Submodular.AttemptWords
