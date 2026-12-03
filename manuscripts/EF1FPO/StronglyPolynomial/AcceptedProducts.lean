import EF1FPO.StronglyPolynomial.ReplayLayout
import EF1FPO.StronglyPolynomial.ExactPathProductsRAM

/-! Fixed output addresses for multiplying the accepted short path factors. -/

set_option autoImplicit false

namespace EF1FPO.V5ReplayPairRAM.TrialReplay.Layout

open V5NativeSearchSetup (dir outputBase factor)
open V5ExactPathProductsRAM (Ports)

def outputPorts : Ports := ⟨312,280,76,612,668⟩

structure OutputAt (n D F : ℕ) (m : Mem) : Prop where
  count : m.index 76 = n
  directory : m.index 612 = dir F D n false
  output : m.index 668 = outputBase F D

theorem product_resident {n D : ℕ} (F : ℕ) (m : Mem) (p : V5Exact.Paths n D) (r : Fin D → ℚ)
    (large : 1024 ≤ F) (out : OutputAt n D F m)
    (hit : V5ReplayRosterRAM.Resident (tape n D F) 260 p m)
    (factors : ∀ i : Fin D, m.data (factor F i.val) = r i) :
    V5ExactPathProductsRAM.Resident outputPorts m (tape n D F).encode p r := by
  let tape := tape n D F
  have er : m.index outputPorts.directory = tape.directory false := out.directory
  have hdr (i : Fin n) : V5ExactPathProductsRAM.header outputPorts m i.val = tape.header false i := by
    rw [V5ExactPathProductsRAM.header,er]
    exact hit.directory false i
  have hp (i : Fin n) : V5ExactPathProductsRAM.head outputPorts m i.val = tape.head false i := by
    rw [V5ExactPathProductsRAM.head,hdr]
    exact hit.base false i
  have dirHigh (i : Fin n) : 288 < m.index outputPorts.directory+i.val := by
    rw [er]
    change 288 < V5NativeSearchSetup.dir F D n false+i.val
    unfold V5NativeSearchSetup.dir
    omega
  have hdrHigh (i : Fin n) : 288 < V5ExactPathProductsRAM.header outputPorts m i.val := by
    rw [hdr]
    change 288 < V5NativeSearchSetup.hdr F D n false i.val
    unfold V5NativeSearchSetup.hdr
    omega
  refine ⟨out.count,.inl (by decide),.inr (by decide),.inr (by decide),
    fun i => .inr (dirHigh i),fun i => .inr (hdrHigh i),?_,?_,?_,?_,?_,?_,?_,factors⟩
  · intro i
    exact .inr (by have h := hdrHigh i; change 288 < _ + 1; omega)
  · intro i
    rw [hp]
    change 288 < V5NativeSearchSetup.head F D n false i.val
    unfold V5NativeSearchSetup.head
    omega
  · intro i
    rw [hdr]
    exact hit.length false i
  · intro i k
    rw [hp]
    exact hit.tail false i k.val k.isLt
  · change 317 < m.index 668
    rw [out.output]
    unfold outputBase
    omega
  · intro i
    change 317 < factor F i.val
    unfold factor
    omega
  · intro i
    left
    change factor F i.val < m.index 668
    rw [out.output]
    have hi := i.isLt
    unfold factor outputBase
    omega

end EF1FPO.V5ReplayPairRAM.TrialReplay.Layout
