import EF1FPO.StronglyPolynomial.TightPathsRAMModel
import EF1FPO.StronglyPolynomial.ReplayRosterRAM
import EF1FPO.StronglyPolynomial.ExactPathProductsRAM

/-! Connect validated output cells to the existing replay and product readers. -/

set_option autoImplicit false

namespace EF1FPO.V5TightPathsRAM

/-- The endpoints and primitive table are caller-owned static replay fields. -/
theorem replay_resident {n D : ℕ} (R : Ports) (a : ℕ) (m t : Mem)
    (p : Fin n → List (Fin D)) (T : V5ReplayRosterRAM.Tape n D)
    (hn : NamesAt R m t T.encode p)
    (hdir : ∀ b, directory R m b = T.directory b)
    (hhdr : ∀ b (i : Fin n), header R m b i.val = T.header b i)
    (hhead : ∀ b (i : Fin n), head R m b i.val = T.head b i)
    (hp : t.index (V5ReplayRosterRAM.left a).primEnd = T.primitive + D)
    (hc : ∀ b, t.index (V5ReplayRosterRAM.ports a b).coordEnd = T.directory b + n)
    (he : ∀ e : Fin D, t.index (T.primitive + e.val) = T.encode e) :
    V5ReplayRosterRAM.Resident T a p t := by
  refine ⟨hp,hc,he,?_,?_,?_,?_⟩
  · intro b i
    obtain ⟨d,h,_,_,_⟩ := hn.2 b i
    have hs : directory R t b = T.directory b := d.trans (hdir b)
    simpa only [header,hs] using h.trans (hhdr b i)
  · intro b i
    obtain ⟨_,h,q,_,_⟩ := hn.2 b i
    have hs : header R t b i.val = T.header b i := h.trans (hhdr b i)
    simpa only [head,hs] using q.trans (hhead b i)
  · intro b i
    simpa only [hhdr b i] using (hn.2 b i).2.2.2.1
  · intro b i j hj
    simpa only [hhead b i] using (hn.2 b i).2.2.2.2 j hj

/-- Either side supplies the exact length and address names used by the product
reader. Its scalar factor and output separation premises are independent. -/
theorem product_names {n D : ℕ} (R : Ports) (P : V5ExactPathProductsRAM.Ports)
    (b : Bool) (m t : Mem) (p : Fin n → List (Fin D)) (enc : Fin D → ℕ)
    (hn : NamesAt R m t enc p) (hdir : t.index P.directory = directory R t b) :
    (∀ i : Fin n, t.index (V5ExactPathProductsRAM.header P t i.val+1) = (p i).length) ∧
    ∀ (i : Fin n) (j : Fin (p i).length),
      t.index (V5ExactPathProductsRAM.head P t i.val+1+j.val) = enc (p i)[j.val] := by
  have hdr (i : Fin n) : V5ExactPathProductsRAM.header P t i.val = header R m b i.val := by
    rw [V5ExactPathProductsRAM.header,hdir]
    exact (hn.2 b i).2.1
  have hd (i : Fin n) : V5ExactPathProductsRAM.head P t i.val = head R m b i.val := by
    have h : V5ExactPathProductsRAM.head P t i.val = head R t b i.val := by
      simp only [V5ExactPathProductsRAM.head,V5ExactPathProductsRAM.header,hdir,head,header]
    exact h.trans (hn.2 b i).2.2.1
  exact ⟨fun i => by simpa only [hdr i] using (hn.2 b i).2.2.2.1,
    fun i j => by simpa only [hd i] using (hn.2 b i).2.2.2.2 j.val j.isLt⟩

end EF1FPO.V5TightPathsRAM
