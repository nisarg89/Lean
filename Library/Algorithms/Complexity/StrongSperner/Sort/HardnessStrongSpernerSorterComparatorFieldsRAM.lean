import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterComparatorNumeric
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed five-case comparator descriptor selector

The writer has six target registers, the two current comparator wires,
and five fresh output-wire addresses.  It selects exactly one of the
five manuscript comparator gates and fills all six descriptor fields.
All source is uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterComparatorFieldsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterComparatorNumeric

private def sourceName (x : String) : Prop :=
  x ≠ "gate.bit0" ∧ x ≠ "gate.bit1" ∧
    x ≠ "gate.arity" ∧ x ≠ "gate.u" ∧
    x ≠ "gate.v" ∧ x ≠ "gate.w"

private theorem sourcePreserved
    (σ : Env) (x y : String) (v : ℕ)
    (h : sourceName x)
    (hy : y = "gate.bit0" ∨ y = "gate.bit1" ∨
      y = "gate.arity" ∨ y = "gate.u" ∨
      y = "gate.v" ∨ y = "gate.w") :
    (σ.setVar y v).vars x = σ.vars x := by
  rcases h with ⟨h0, h1, har, hu, hv, hw⟩
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Env.setVar, h0, h1, har, hu, hv, hw]

/-- All record branches have the same six assignments; only the
literal tag and three source register names change. -/
def putComparatorRecord
    (tag ar : ℕ) (x y z : String) : Com :=
  .seq (.assign "gate.bit0" (.lit 0))
    (.seq (.assign "gate.bit1" (.lit tag))
      (.seq (.assign "gate.arity" (.lit ar))
        (.seq (.assign "gate.u" (.var x))
          (.seq (.assign "gate.v" (.var y))
            (.assign "gate.w" (.var z))))))

private theorem evalSource
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hB : v < B)
    (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hB))

/-- One fixed record writer has cost twelve.  All reads come from
registers disjoint from its six output registers. -/
theorem putComparatorRecord_run
    (B tag ar u v w : ℕ)
    (x y z : String) (σ : Env)
    (hB : 3 < B)
    (htag : tag < B) (har : ar < B)
    (hu : u < B) (hv : v < B) (hw : w < B)
    (hxName : sourceName x)
    (hyName : sourceName y)
    (hzName : sourceName z)
    (hx : σ.vars x = u)
    (hy : σ.vars y = v)
    (hz : σ.vars z = w) :
    ∃ τ, Run B (putComparatorRecord tag ar x y z)
      σ τ 12 ∧
      (τ.vars "gate.bit0", τ.vars "gate.bit1",
       τ.vars "gate.arity", τ.vars "gate.u",
       τ.vars "gate.v", τ.vars "gate.w") =
        (0, tag, ar, u, v, w) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  let σ0 := σ.setVar "gate.bit0" 0
  let σ1 := σ0.setVar "gate.bit1" tag
  let σ2 := σ1.setVar "gate.arity" ar
  let σ3 := σ2.setVar "gate.u" u
  let σ4 := σ3.setVar "gate.v" v
  let τ := σ4.setVar "gate.w" w
  have r0 : Run B (.assign "gate.bit0" (.lit 0))
      σ σ0 2 := by
    simpa [σ0, Expr.size] using
      (Run.assign (evalB_lit (B := B)
        (by omega : 0 < B)))
  have r1 : Run B (.assign "gate.bit1" (.lit tag))
      σ0 σ1 2 := by
    simpa [σ1, Expr.size] using
      (Run.assign (evalB_lit (B := B) htag))
  have r2 : Run B (.assign "gate.arity" (.lit ar))
      σ1 σ2 2 := by
    simpa [σ2, Expr.size] using
      (Run.assign (evalB_lit (B := B) har))
  have hxu : σ2.vars x = u := by
    rw [sourcePreserved σ1 x "gate.arity" ar hxName
      (Or.inr (Or.inr (Or.inl rfl)))]
    rw [sourcePreserved σ0 x "gate.bit1" tag hxName
      (Or.inr (Or.inl rfl))]
    rw [sourcePreserved σ x "gate.bit0" 0 hxName
      (Or.inl rfl)]
    exact hx
  have r3 : Run B (.assign "gate.u" (.var x))
      σ2 σ3 2 := by
    simpa [σ3, Expr.size] using
      (Run.assign (evalSource σ2 x u hu hxu))
  have hyv : σ3.vars y = v := by
    rw [sourcePreserved σ2 y "gate.u" u hyName
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    rw [sourcePreserved σ1 y "gate.arity" ar hyName
      (Or.inr (Or.inr (Or.inl rfl)))]
    rw [sourcePreserved σ0 y "gate.bit1" tag hyName
      (Or.inr (Or.inl rfl))]
    rw [sourcePreserved σ y "gate.bit0" 0 hyName
      (Or.inl rfl)]
    exact hy
  have r4 : Run B (.assign "gate.v" (.var y))
      σ3 σ4 2 := by
    simpa [σ4, Expr.size] using
      (Run.assign (evalSource σ3 y v hv hyv))
  have hzw : σ4.vars z = w := by
    rw [sourcePreserved σ3 z "gate.v" v hzName
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    rw [sourcePreserved σ2 z "gate.u" u hzName
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    rw [sourcePreserved σ1 z "gate.arity" ar hzName
      (Or.inr (Or.inr (Or.inl rfl)))]
    rw [sourcePreserved σ0 z "gate.bit1" tag hzName
      (Or.inr (Or.inl rfl))]
    rw [sourcePreserved σ z "gate.bit0" 0 hzName
      (Or.inl rfl)]
    exact hz
  have r5 : Run B (.assign "gate.w" (.var z))
      σ4 τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (evalSource σ4 z w hw hzw))
  have r := r0.seq (r1.seq (r2.seq
    (r3.seq (r4.seq r5))))
  exact ⟨τ,
    by simpa [putComparatorRecord] using r,
    by simp [τ, σ4, σ3, σ2, σ1,
      σ0, Env.setVar],
    by simp [τ, σ4, σ3, σ2, σ1,
      σ0, Env.setVar],
    by simp [τ, σ4, σ3, σ2, σ1,
      σ0, Env.setVar],
    by simp [τ, σ4, σ3, σ2, σ1,
      σ0, Env.setVar]⟩

/-- The sorter-stage input registers have already been prepared by
the current wire-map lookup and the fresh-wire address calculator. -/
def Prepared (left right base slot : ℕ)
    (σ : Env) : Prop :=
  σ.vars "sorter.slot" = slot ∧
  σ.vars "sorter.left" = left ∧
  σ.vars "sorter.right" = right ∧
  σ.vars "sorter.fresh0" = base ∧
  σ.vars "sorter.fresh1" = base + 1 ∧
  σ.vars "sorter.fresh2" = base + 2 ∧
  σ.vars "sorter.fresh3" = base + 3 ∧
  σ.vars "sorter.fresh4" = base + 4 ∧
  σ.vars "sorter.zero" = 0

/-- One fixed five-way decision tree, independent of the circuit and
of the copy count. -/
def chooseSorterComparatorFields : Com :=
  .ite (.eq (.var "sorter.slot") (.lit 0))
    (putComparatorRecord 0 2
      "sorter.left" "sorter.fresh0" "sorter.zero")
    (.ite (.eq (.var "sorter.slot") (.lit 1))
      (putComparatorRecord 0 2
        "sorter.right" "sorter.fresh1" "sorter.zero")
      (.ite (.eq (.var "sorter.slot") (.lit 2))
        (putComparatorRecord 1 3
          "sorter.fresh0" "sorter.fresh1"
          "sorter.fresh2")
        (.ite (.eq (.var "sorter.slot") (.lit 3))
          (putComparatorRecord 1 3
            "sorter.left" "sorter.right"
            "sorter.fresh3")
          (putComparatorRecord 0 2
            "sorter.fresh3" "sorter.fresh4"
            "sorter.zero"))))

private theorem evalSlot
    (B slot : ℕ) (σ : Env)
    (hslot : slot < B)
    (hσ : σ.vars "sorter.slot" = slot)
    (k : ℕ) (hk : k < B) :
    (Cond.eq (.var "sorter.slot")
      (.lit k)).evalB B σ =
        some (decide (slot = k)) := by
  simpa only [Bool.beq_eq_decide_eq] using
    (evalB_condEq
      (evalSource σ "sorter.slot" slot hslot hσ)
      (evalB_lit hk))

private theorem names (x : String)
    (hx : x = "sorter.left" ∨
      x = "sorter.right" ∨
      x = "sorter.fresh0" ∨
      x = "sorter.fresh1" ∨
      x = "sorter.fresh2" ∨
      x = "sorter.fresh3" ∨
      x = "sorter.fresh4" ∨
      x = "sorter.zero") : sourceName x := by
  rcases hx with rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    simp [sourceName]

/-- The fixed comparator selector fills exactly the descriptor for
its selected slot; the highest branch cost is 28 RAM units. -/
theorem chooseSorterComparatorFields_spec
    (left right base B : ℕ)
    (slot : Fin 5)
    (hB : 5 < B)
    (hleft : left < B)
    (hright : right < B)
    (hbase : base + 4 < B) :
    Spec B
      (Prepared left right base slot.val)
      chooseSorterComparatorFields
      (fun σ τ =>
        (τ.vars "gate.bit0", τ.vars "gate.bit1",
         τ.vars "gate.arity", τ.vars "gate.u",
         τ.vars "gate.v", τ.vars "gate.w") =
          (let d := comparatorDescriptor left right
             base slot.val;
           (d.tag0, d.tag1, d.arity,
            d.first, d.second, d.third)) ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
        τ.out = σ.out)
      28 := by
  intro σ hprep
  rcases hprep with
    ⟨hslot, hl, hr, hf0, hf1,
      hf2, hf3, hf4, hz⟩
  have e0 := evalSlot B slot.val σ
    (slot.isLt.trans (by omega : 5 < B))
    hslot 0 (by omega)
  have e1 := evalSlot B slot.val σ
    (slot.isLt.trans (by omega : 5 < B))
    hslot 1 (by omega)
  have e2 := evalSlot B slot.val σ
    (slot.isLt.trans (by omega : 5 < B))
    hslot 2 (by omega)
  have e3 := evalSlot B slot.val σ
    (slot.isLt.trans (by omega : 5 < B))
    hslot 3 (by omega)
  fin_cases slot
  · obtain ⟨τ, r, hfields, harr, hin, hout⟩ :=
      putComparatorRecord_run B 0 2 left base 0
        "sorter.left" "sorter.fresh0"
        "sorter.zero" σ (by omega : 3 < B)
        (by omega) (by omega)
        hleft (by omega) (by omega)
        (by simp [sourceName])
        (by simp [sourceName])
        (by simp [sourceName])
        hl hf0 hz
    have rr : Run B chooseSorterComparatorFields
        σ τ 28 := by
      exact (Run.ite_true
        (by simpa using e0) r).mono
        (by norm_num [Cond.size, Expr.size])
    exact ⟨τ, rr,
      by simpa [comparatorDescriptor] using hfields,
      harr, hin, hout⟩
  · obtain ⟨τ, r, hfields, harr, hin, hout⟩ :=
      putComparatorRecord_run B 0 2 right
        (base + 1) 0
        "sorter.right" "sorter.fresh1"
        "sorter.zero" σ (by omega : 3 < B)
        (by omega) (by omega)
        hright (by omega) (by omega)
        (by simp [sourceName])
        (by simp [sourceName])
        (by simp [sourceName])
        hr hf1 hz
    have rr1 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 1))
          (putComparatorRecord 0 2
            "sorter.right" "sorter.fresh1"
            "sorter.zero")
          (.ite (.eq (.var "sorter.slot") (.lit 2))
            (putComparatorRecord 1 3
              "sorter.fresh0" "sorter.fresh1"
              "sorter.fresh2")
            (.ite (.eq (.var "sorter.slot") (.lit 3))
              (putComparatorRecord 1 3
                "sorter.left" "sorter.right"
                "sorter.fresh3")
              (putComparatorRecord 0 2
                "sorter.fresh3" "sorter.fresh4"
                "sorter.zero"))))
        σ τ 24 := by
      exact (Run.ite_true
        (by simpa using e1) r).mono
        (by norm_num [Cond.size, Expr.size])
    have rr : Run B chooseSorterComparatorFields
        σ τ 28 := by
      exact (Run.ite_false
        (by simpa using e0) rr1).mono
        (by norm_num [Cond.size, Expr.size])
    exact ⟨τ, rr,
      by simpa [comparatorDescriptor] using hfields,
      harr, hin, hout⟩
  · obtain ⟨τ, r, hfields, harr, hin, hout⟩ :=
      putComparatorRecord_run B 1 3 base
        (base + 1) (base + 2)
        "sorter.fresh0" "sorter.fresh1"
        "sorter.fresh2" σ (by omega : 3 < B)
        (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by simp [sourceName])
        (by simp [sourceName])
        (by simp [sourceName])
        hf0 hf1 hf2
    have rr2 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 2))
          (putComparatorRecord 1 3
            "sorter.fresh0" "sorter.fresh1"
            "sorter.fresh2")
          (.ite (.eq (.var "sorter.slot") (.lit 3))
            (putComparatorRecord 1 3
              "sorter.left" "sorter.right"
              "sorter.fresh3")
            (putComparatorRecord 0 2
              "sorter.fresh3" "sorter.fresh4"
              "sorter.zero"))) σ τ 20 := by
      exact (Run.ite_true
        (by simpa using e2) r).mono
        (by norm_num [Cond.size, Expr.size])
    have rr1 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 1))
          (putComparatorRecord 0 2
            "sorter.right" "sorter.fresh1"
            "sorter.zero")
          (.ite (.eq (.var "sorter.slot") (.lit 2))
            (putComparatorRecord 1 3
              "sorter.fresh0" "sorter.fresh1"
              "sorter.fresh2")
            (.ite (.eq (.var "sorter.slot") (.lit 3))
              (putComparatorRecord 1 3
                "sorter.left" "sorter.right"
                "sorter.fresh3")
              (putComparatorRecord 0 2
                "sorter.fresh3" "sorter.fresh4"
                "sorter.zero")))) σ τ 24 := by
      exact (Run.ite_false
        (by simpa using e1) rr2).mono
        (by norm_num [Cond.size, Expr.size])
    have rr : Run B chooseSorterComparatorFields
        σ τ 28 := by
      exact (Run.ite_false
        (by simpa using e0) rr1).mono
        (by norm_num [Cond.size, Expr.size])
    exact ⟨τ, rr,
      by simpa [comparatorDescriptor] using hfields,
      harr, hin, hout⟩
  · obtain ⟨τ, r, hfields, harr, hin, hout⟩ :=
      putComparatorRecord_run B 1 3 left right
        (base + 3)
        "sorter.left" "sorter.right"
        "sorter.fresh3" σ (by omega : 3 < B)
        (by omega) (by omega)
        hleft hright (by omega)
        (by simp [sourceName])
        (by simp [sourceName])
        (by simp [sourceName])
        hl hr hf3
    have rr3 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 3))
          (putComparatorRecord 1 3
            "sorter.left" "sorter.right"
            "sorter.fresh3")
          (putComparatorRecord 0 2
            "sorter.fresh3" "sorter.fresh4"
            "sorter.zero")) σ τ 16 := by
      exact (Run.ite_true
        (by simpa using e3) r).mono
        (by norm_num [Cond.size, Expr.size])
    have rr2 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 2))
          (putComparatorRecord 1 3
            "sorter.fresh0" "sorter.fresh1"
            "sorter.fresh2")
          (.ite (.eq (.var "sorter.slot") (.lit 3))
            (putComparatorRecord 1 3
              "sorter.left" "sorter.right"
              "sorter.fresh3")
            (putComparatorRecord 0 2
              "sorter.fresh3" "sorter.fresh4"
              "sorter.zero"))) σ τ 20 := by
      exact (Run.ite_false
        (by simpa using e2) rr3).mono
        (by norm_num [Cond.size, Expr.size])
    have rr1 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 1))
          (putComparatorRecord 0 2
            "sorter.right" "sorter.fresh1"
            "sorter.zero")
          (.ite (.eq (.var "sorter.slot") (.lit 2))
            (putComparatorRecord 1 3
              "sorter.fresh0" "sorter.fresh1"
              "sorter.fresh2")
            (.ite (.eq (.var "sorter.slot") (.lit 3))
              (putComparatorRecord 1 3
                "sorter.left" "sorter.right"
                "sorter.fresh3")
              (putComparatorRecord 0 2
                "sorter.fresh3" "sorter.fresh4"
                "sorter.zero")))) σ τ 24 := by
      exact (Run.ite_false
        (by simpa using e1) rr2).mono
        (by norm_num [Cond.size, Expr.size])
    have rr : Run B chooseSorterComparatorFields
        σ τ 28 := by
      exact (Run.ite_false
        (by simpa using e0) rr1).mono
        (by norm_num [Cond.size, Expr.size])
    exact ⟨τ, rr,
      by simpa [comparatorDescriptor] using hfields,
      harr, hin, hout⟩
  · obtain ⟨τ, r, hfields, harr, hin, hout⟩ :=
      putComparatorRecord_run B 0 2
        (base + 3) (base + 4) 0
        "sorter.fresh3" "sorter.fresh4"
        "sorter.zero" σ (by omega : 3 < B)
        (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by simp [sourceName])
        (by simp [sourceName])
        (by simp [sourceName])
        hf3 hf4 hz
    have rr3 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 3))
          (putComparatorRecord 1 3
            "sorter.left" "sorter.right"
            "sorter.fresh3")
          (putComparatorRecord 0 2
            "sorter.fresh3" "sorter.fresh4"
            "sorter.zero")) σ τ 16 := by
      exact (Run.ite_false
        (by simpa using e3) r).mono
        (by norm_num [Cond.size, Expr.size])
    have rr2 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 2))
          (putComparatorRecord 1 3
            "sorter.fresh0" "sorter.fresh1"
            "sorter.fresh2")
          (.ite (.eq (.var "sorter.slot") (.lit 3))
            (putComparatorRecord 1 3
              "sorter.left" "sorter.right"
              "sorter.fresh3")
            (putComparatorRecord 0 2
              "sorter.fresh3" "sorter.fresh4"
              "sorter.zero"))) σ τ 20 := by
      exact (Run.ite_false
        (by simpa using e2) rr3).mono
        (by norm_num [Cond.size, Expr.size])
    have rr1 : Run B
        (.ite (.eq (.var "sorter.slot") (.lit 1))
          (putComparatorRecord 0 2
            "sorter.right" "sorter.fresh1"
            "sorter.zero")
          (.ite (.eq (.var "sorter.slot") (.lit 2))
            (putComparatorRecord 1 3
              "sorter.fresh0" "sorter.fresh1"
              "sorter.fresh2")
            (.ite (.eq (.var "sorter.slot") (.lit 3))
              (putComparatorRecord 1 3
                "sorter.left" "sorter.right"
                "sorter.fresh3")
              (putComparatorRecord 0 2
                "sorter.fresh3" "sorter.fresh4"
                "sorter.zero")))) σ τ 24 := by
      exact (Run.ite_false
        (by simpa using e1) rr2).mono
        (by norm_num [Cond.size, Expr.size])
    have rr : Run B chooseSorterComparatorFields
        σ τ 28 := by
      exact (Run.ite_false
        (by simpa using e0) rr1).mono
        (by norm_num [Cond.size, Expr.size])
    exact ⟨τ, rr,
      by simpa [comparatorDescriptor] using hfields,
      harr, hin, hout⟩

end StrongSpernerSorterComparatorFieldsRAM
end FairDivision.FE.Hardness
