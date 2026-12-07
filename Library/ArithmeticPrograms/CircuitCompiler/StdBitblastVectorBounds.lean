import ArithmeticPrograms.CircuitCompiler.StdBitblastNodeBounds
import Std.Sat.AIG.RefVecOperator
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Not
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Neg
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Sub
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Eq
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Operations.Ult
import Mathlib.Tactic

/-!
# Counted vector operations in the existing Std bit-blaster

The actual upstream map, zip, fold and conditional loops append at most
one supplied primitive budget per bit. Instantiations give zero new
nodes for complement, 12w for negation, 24w for subtraction, 4w for word
equality, and 6w for unsigned comparison. Their semantic correctness
is supplied by the upstream library's existing denotation theorems.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.StdBitblastVectorBounds

open Std.Sat Std.Tactic.BVDecide
open BVExpr.bitblast
open FairDivision.Optimization.StdBitblastNodeBounds

variable {α : Type} [Hashable α] [DecidableEq α]

theorem map_go_size {len : ℕ}
    (f : (aig : AIG α) → AIG.Ref aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.Ref f] [AIG.RefVec.LawfulMapOperator α f]
    (K : ℕ) (hK : ∀ aig ref, (f aig ref).aig.decls.size ≤ aig.decls.size + K)
    (aig : AIG α) (curr : ℕ) (hcurr : curr ≤ len) (acc : AIG.RefVec aig curr)
    (input : AIG.RefVec aig len) :
    (AIG.RefVec.map.go aig curr hcurr acc input f).aig.decls.size ≤
      aig.decls.size + K * (len - curr) := by
  rw [AIG.RefVec.map.go]
  split
  next hlt =>
    let next := f aig (input.get curr hlt)
    let hle := AIG.LawfulOperator.le_size (f := f) aig (input.get curr hlt)
    have hStep := hK aig (input.get curr hlt)
    have hRest := map_go_size f K hK next.aig (curr + 1) (by omega)
      ((acc.cast hle).push next.ref) (input.cast hle)
    have hDiff : len - curr = (len - (curr + 1)) + 1 := by omega
    dsimp only [next] at *
    nlinarith
  next hstop => simp
termination_by len - curr

theorem map_size {len : ℕ} (aig : AIG α) (target : AIG.RefVec.MapTarget aig len)
    (K : ℕ) (hK : ∀ aig ref, (target.func aig ref).aig.decls.size ≤ aig.decls.size + K) :
    (AIG.RefVec.map aig target).aig.decls.size ≤ aig.decls.size + K * len := by
  simpa only [AIG.RefVec.map, Nat.sub_zero] using
    map_go_size target.func K hK aig 0 (by omega) _ target.vec

theorem zip_go_size {len : ℕ}
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator α f]
    (K : ℕ) (hK : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + K)
    (aig : AIG α) (curr : ℕ) (hcurr : curr ≤ len) (acc : AIG.RefVec aig curr)
    (left right : AIG.RefVec aig len) :
    (AIG.RefVec.zip.go aig curr acc hcurr left right f).aig.decls.size ≤
      aig.decls.size + K * (len - curr) := by
  rw [AIG.RefVec.zip.go]
  split
  next hlt =>
    let input : AIG.BinaryInput aig := ⟨left.get curr hlt, right.get curr hlt⟩
    let next := f aig input
    let hle := AIG.LawfulOperator.le_size (f := f) aig input
    have hStep := hK aig input
    have hRest := zip_go_size f K hK next.aig (curr + 1) (by omega)
      ((acc.cast hle).push next.ref) (left.cast hle) (right.cast hle)
    have hDiff : len - curr = (len - (curr + 1)) + 1 := by omega
    dsimp only [input, next] at *
    nlinarith
  next hstop => simp
termination_by len - curr

theorem zip_size {len : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig len)
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f] [AIG.RefVec.LawfulZipOperator α f]
    (K : ℕ) (hK : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + K) :
    (AIG.RefVec.zip aig input f).aig.decls.size ≤ aig.decls.size + K * len := by
  simpa only [AIG.RefVec.zip, Nat.sub_zero] using
    zip_go_size f K hK aig 0 (by omega) _ input.lhs input.rhs

theorem fold_go_size {len : ℕ}
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (K : ℕ) (hK : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + K)
    (aig : AIG α) (acc : AIG.Ref aig) (curr : ℕ) (input : AIG.RefVec aig len) :
    (AIG.RefVec.fold.go aig acc curr len input f).aig.decls.size ≤
      aig.decls.size + K * (len - curr) := by
  rw [AIG.RefVec.fold.go]
  split
  next hlt =>
    let pair : AIG.BinaryInput aig := ⟨acc, input.get curr hlt⟩
    let next := f aig pair
    let hle := AIG.LawfulOperator.le_size (f := f) aig pair
    have hStep := hK aig pair
    have hRest := fold_go_size f K hK next.aig next.ref (curr + 1) (input.cast hle)
    have hDiff : len - curr = (len - (curr + 1)) + 1 := by omega
    dsimp only [pair, next] at *
    nlinarith
  next hstop => simp
termination_by len - curr

theorem fold_size {len : ℕ} (aig : AIG α) (input : AIG.RefVec aig len)
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (K : ℕ) (hK : ∀ aig input, (f aig input).aig.decls.size ≤ aig.decls.size + K) :
    (AIG.RefVec.fold aig input f).aig.decls.size ≤ aig.decls.size + K * len := by
  simpa only [AIG.RefVec.fold, Nat.sub_zero] using
    fold_go_size f K hK aig (aig.mkConstCached true) 0 input

theorem ite_go_size {w : ℕ} (aig : AIG α) (curr : ℕ) (hcurr : curr ≤ w)
    (discr : AIG.Ref aig) (left right : AIG.RefVec aig w) (acc : AIG.RefVec aig curr) :
    (AIG.RefVec.ite.go aig curr hcurr discr left right acc).aig.decls.size ≤
      aig.decls.size + 3 * (w - curr) := by
  rw [AIG.RefVec.ite.go]
  split
  next hlt =>
    let input : AIG.TernaryInput aig := ⟨discr, left.get curr hlt, right.get curr hlt⟩
    let next := aig.mkIfCached input
    let hle := AIG.LawfulOperator.le_size (f := AIG.mkIfCached) aig input
    have hStep := mkIf_size aig input
    have hRest := ite_go_size next.aig (curr + 1) (by omega)
      (discr.cast hle) (left.cast hle) (right.cast hle) ((acc.cast hle).push next.ref)
    dsimp only [input, next] at *
    omega
  next hstop => simp
termination_by w - curr

theorem ite_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec.IfInput aig w) :
    (AIG.RefVec.ite aig input).aig.decls.size ≤ aig.decls.size + 3 * w := by
  simpa only [AIG.RefVec.ite, Nat.sub_zero] using
    ite_go_size aig 0 (by omega) input.discr input.lhs input.rhs _

theorem not_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNot aig input).aig.decls.size = aig.decls.size := by
  have hUpper := map_size aig ⟨input, AIG.mkNotCached⟩ 0 (fun _ _ => by rfl)
  have hLower := AIG.LawfulVecOperator.le_size (f := blastNot) aig input
  dsimp only [blastNot] at hLower ⊢
  omega

theorem neg_size {w : ℕ} (aig : AIG α) (input : AIG.RefVec aig w) :
    (blastNeg aig input).aig.decls.size ≤ aig.decls.size + 12 * w := by
  have h := blastAdd_size (blastNot aig input).aig
    ⟨(blastNot aig input).vec, blastConst (blastNot aig input).aig (BitVec.ofNat w 1)⟩
  simpa only [blastNeg, not_size] using h

theorem sub_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (blastSub aig input).aig.decls.size ≤ aig.decls.size + 24 * w := by
  let next := blastNeg aig input.rhs
  let left := input.lhs.cast (AIG.LawfulVecOperator.le_size (f := blastNeg) aig input.rhs)
  have h₁ := neg_size aig input.rhs
  have h₂ := blastAdd_size next.aig ⟨left, next.vec⟩
  change (blastAdd next.aig ⟨left, next.vec⟩).aig.decls.size ≤ aig.decls.size + 24 * w
  dsimp only [next] at *
  omega

theorem eq_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkEq aig input).aig.decls.size ≤ aig.decls.size + 4 * w := by
  let zipped := AIG.RefVec.zip aig input AIG.mkBEqCached
  have h₁ := zip_size aig input AIG.mkBEqCached 3 mkBEq_size
  have h₂ := fold_size zipped.aig zipped.vec AIG.mkAndCached 1 mkAnd_size
  change (AIG.RefVec.fold zipped.aig zipped.vec AIG.mkAndCached).aig.decls.size ≤ aig.decls.size + 4 * w
  dsimp only [zipped] at *
  omega

theorem ult_size {w : ℕ} (aig : AIG α) (input : AIG.BinaryRefVec aig w) :
    (BVPred.mkUlt aig input).aig.decls.size ≤ aig.decls.size + 6 * w := by
  let next := blastNot aig input.rhs
  let left := input.lhs.cast (AIG.LawfulVecOperator.le_size (f := blastNot) aig input.rhs)
  have h := overflow_size next.aig ⟨w, ⟨left, next.vec⟩, next.aig.mkConstCached true⟩
  simpa only [BVPred.mkUlt, AIG.mkNotCached, not_size, next] using h

end FairDivision.Optimization.StdBitblastVectorBounds
