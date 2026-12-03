import EF1FPO.StronglyPolynomial.RuntimeWorkspace

/-! Use the runtime address layout after unrelated recorder initialization. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.RuntimePlacement

open RuntimeWorkspace
open V5NativeSearchSetup (Mem Inputs)

def headers : List ℕ := [232,233,234,235,236,237,552,554,556,558,578,562,610,560,576,684,682,690,704,706,572,694,574,570,604,606,674,676,680,678,588,592,594,590]

theorem rebase {grid : Bool} {n m root val rho weight X : ℕ} {s a : Mem} (b : Mem)
    (p : Placement grid n m root val rho weight X s a)
    (index : ∀ j ∈ headers, b.index j = a.index j)
    (phi : b.data (root+n) = b.data 6) :
    Placement grid n m root val rho weight X b b := by
  exact {
    solver := ⟨(index 232 (by decide)).trans p.solver.1,(index 233 (by decide)).trans p.solver.2.1,(index 234 (by decide)).trans p.solver.2.2.1,(index 235 (by decide)).trans p.solver.2.2.2.1,(index 236 (by decide)).trans p.solver.2.2.2.2.1,(index 237 (by decide)).trans p.solver.2.2.2.2.2⟩,
    agents := (index 552 (by decide)).trans p.agents,
    goods := (index 554 (by decide)).trans p.goods,
    valuations := (index 556 (by decide)).trans p.valuations,
    ratios := (index 558 (by decide)).trans p.ratios,
    centers := (index 578 (by decide)).trans p.centers,
    arena := (index 562 (by decide)).trans p.arena,
    factors := (index 610 (by decide)).trans p.factors,
    phiReg := (index 560 (by decide)).trans p.phiReg,
    count := (index 576 (by decide)).trans p.count,
    ordinal := (index 684 (by decide)).trans p.ordinal,
    scaledMat := (index 682 (by decide)).trans p.scaledMat,
    capture := (index 690 (by decide)).trans p.capture,
    spill := (index 704 (by decide)).trans p.spill,
    query := (index 706 (by decide)).trans p.query,
    levTrue := (index 572 (by decide)).trans p.levTrue,
    gainTrue := (index 694 (by decide)).trans p.gainTrue,
    levShort := (index 574 (by decide)).trans p.levShort,
    gainShort := (index 570 (by decide)).trans p.gainShort,
    forest := (index 604 (by decide)).trans p.forest,
    edge := (index 606 (by decide)).trans p.edge,
    send := (index 674 (by decide)).trans p.send,
    recv := (index 676 (by decide)).trans p.recv,
    floorExp := (index 680 (by decide)).trans p.floorExp,
    rowInput := (index 678 (by decide)).trans p.rowInput,
    rowWeights := (index 588 (by decide)).trans p.rowWeights,
    rowLevels := (index 592 (by decide)).trans p.rowLevels,
    rowMarks := (index 594 (by decide)).trans p.rowMarks,
    rowRecords := (index 590 (by decide)).trans p.rowRecords,
    phi := phi,
    data := fun _ _ => rfl,
    index := fun _ _ => rfl,
    high := fun _ _ => rfl }

end EF1FPO.StronglyPolynomial.RuntimePlacement
