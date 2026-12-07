import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerConstantDescriptorStepRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed eleven-record constant prefix

The command below is a literal eleven-step straight-line program. It
is fixed independently of every StrongSperner input. Each step selects
one compile-time record and stores it into the public descriptor
arrays.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerConstantPrefixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerConstantDescriptorStepRAM
open StrongSpernerDescriptorCellStoreRAM

/-- Set the public cursor to the constant gate index, then store the
corresponding literal record. -/
def emitConstantDescriptorAt (g : Fin 11) : Com :=
  .seq (.assign "source.gate.i" (.lit g.val))
    (emitConstantDescriptor g)

theorem emitConstantDescriptorAt_spec
    (N M q B : ℕ) (g : Fin 11)
    (hB : 12 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ => DescriptorPrefixes G g.val σ)
      (emitConstantDescriptorAt g)
      (fun σ τ =>
        DescriptorPrefixes G (g.val + 1) τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      32 := by
  dsimp
  intro σ hprefix
  let υ := σ.setVar "source.gate.i" g.val
  have hrCursor : Run B
      (.assign "source.gate.i" (.lit g.val))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign
        (evalB_lit (by omega : g.val < B))
  have hprefixυ : DescriptorPrefixes
      (freePurifyCircuit N M q) g.val υ := by
    simpa [υ, DescriptorPrefixes] using hprefix
  obtain ⟨τ, hrStore, hprefixτ,
    _, hinτ, houtτ⟩ :=
    (emitConstantDescriptor_spec
      N M q B g hB hwires hgates)
      υ ⟨by simp [υ], hprefixυ⟩
  exact ⟨τ,
    by simpa [emitConstantDescriptorAt]
      using hrCursor.seq hrStore,
    hprefixτ,
    by simpa [υ] using hinτ,
    by simpa [υ] using houtτ⟩

/-- All eleven literal records, with no dynamic branch or lookup. -/
def emitConstantPrefixRecords : Com :=
  .seq (emitConstantDescriptorAt ⟨0, by decide⟩)
    (.seq (emitConstantDescriptorAt ⟨1, by decide⟩)
      (.seq (emitConstantDescriptorAt ⟨2, by decide⟩)
        (.seq (emitConstantDescriptorAt ⟨3, by decide⟩)
          (.seq (emitConstantDescriptorAt ⟨4, by decide⟩)
            (.seq (emitConstantDescriptorAt ⟨5, by decide⟩)
              (.seq (emitConstantDescriptorAt ⟨6, by decide⟩)
                (.seq (emitConstantDescriptorAt ⟨7, by decide⟩)
                  (.seq (emitConstantDescriptorAt ⟨8, by decide⟩)
                    (.seq (emitConstantDescriptorAt ⟨9, by decide⟩)
                      (emitConstantDescriptorAt
                        ⟨10, by decide⟩))))))))))

theorem emitConstantPrefixRecords_spec
    (N M q B : ℕ)
    (hB : 12 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ => DescriptorPrefixes G 0 σ)
      emitConstantPrefixRecords
      (fun σ τ =>
        DescriptorPrefixes G 11 τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (32 * 11) := by
  dsimp
  intro σ h0
  obtain ⟨σ1, r0, h1, i0, o0⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨0, by decide⟩ hB hwires hgates) σ h0
  obtain ⟨σ2, r1, h2, i1, o1⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨1, by decide⟩ hB hwires hgates) σ1 h1
  obtain ⟨σ3, r2, h3, i2, o2⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨2, by decide⟩ hB hwires hgates) σ2 h2
  obtain ⟨σ4, r3, h4, i3, o3⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨3, by decide⟩ hB hwires hgates) σ3 h3
  obtain ⟨σ5, r4, h5, i4, o4⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨4, by decide⟩ hB hwires hgates) σ4 h4
  obtain ⟨σ6, r5, h6, i5, o5⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨5, by decide⟩ hB hwires hgates) σ5 h5
  obtain ⟨σ7, r6, h7, i6, o6⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨6, by decide⟩ hB hwires hgates) σ6 h6
  obtain ⟨σ8, r7, h8, i7, o7⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨7, by decide⟩ hB hwires hgates) σ7 h7
  obtain ⟨σ9, r8, h9, i8, o8⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨8, by decide⟩ hB hwires hgates) σ8 h8
  obtain ⟨σ10, r9, h10, i9, o9⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨9, by decide⟩ hB hwires hgates) σ9 h9
  obtain ⟨τ, r10, h11, i10, o10⟩ :=
    (emitConstantDescriptorAt_spec N M q B
      ⟨10, by decide⟩ hB hwires hgates) σ10 h10
  refine ⟨τ, ?_, h11, ?_, ?_⟩
  · simpa [emitConstantPrefixRecords, Nat.mul_comm,
      Nat.mul_add, Nat.add_assoc] using
      r0.seq (r1.seq (r2.seq (r3.seq
        (r4.seq (r5.seq (r6.seq (r7.seq
          (r8.seq (r9.seq r10)))))))))
  · rw [i10, i9, i8, i7, i6, i5,
      i4, i3, i2, i1, i0]
  · rw [o10, o9, o8, o7, o6, o5,
      o4, o3, o2, o1, o0]

/-- Advance the descriptor cursor to the first free-root cycle gate. -/
def emitConstantPrefix : Com :=
  .seq emitConstantPrefixRecords
    (.assign "source.gate.i" (.lit 11))

theorem emitConstantPrefix_spec
    (N M q B : ℕ)
    (hB : 12 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ => DescriptorPrefixes G 0 σ)
      emitConstantPrefix
      (fun σ τ =>
        DescriptorPrefixes G 11 τ ∧
        τ.vars "source.gate.i" = 11 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (32 * 11 + 2) := by
  dsimp
  intro σ hprefix
  obtain ⟨υ, hrRecords, hprefixυ,
    hinυ, houtυ⟩ :=
    (emitConstantPrefixRecords_spec
      N M q B hB hwires hgates) σ hprefix
  let τ := υ.setVar "source.gate.i" 11
  have hrCursor : Run B
      (.assign "source.gate.i" (.lit 11))
      υ τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign
        (evalB_lit (by omega : 11 < B))
  exact ⟨τ,
    by simpa [emitConstantPrefix] using
      hrRecords.seq hrCursor,
    by simpa [τ, DescriptorPrefixes]
      using hprefixυ,
    by simp [τ],
    by simpa [τ] using hinυ,
    by simpa [τ] using houtυ⟩

end StrongSpernerConstantPrefixRAM
end FairDivision.FE.Hardness
