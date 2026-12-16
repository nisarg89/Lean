import SantaClaus.Gap.RawValidity
import SantaClaus.Gap.RowFP

/-! Local matrix responses and projections. These operations supply the
entire numbered row description from the scalar-level input data. -/
noncomputable section
namespace SantaClaus.QueryNetwork.RawFields
open Complexity Index FFE
variable (r : RawFields) (e : Alphabet) (u : CodeFieldˣ ≃ Fin 16383)

def response (i k z : ℕ) := r.rankSeed e fun t b l j =>
  ∑ a ∈ Finset.range r.width, r.localX i k t j a * r.seed e z t b l a

def projection (i d k z y : ℕ) := r.rankSeed e fun t b l j =>
  let a := r.seed e z t b l 0
  if j = 0 then a + unitCode u b *
    ((∑ q ∈ Finset.range r.width, r.u d i t q * r.seed e y t b l q) - r.claim e k i t * a)
  else r.seed e z t b l j - a * r.v d i t j

def zeroToken := r.rankSeed e (fun _ _ _ _ => 0)
def digits := min (r.tokenBase ^ r.stages) r.cap
def hist := min ((r.tokenBase * (r.tokenBase * r.tokenBase)) ^ r.stages) r.cap

def rowData : RowData where
  stages := r.stages
  base := r.tokenBase
  hist := r.hist
  digits := r.digits
  claims := r.claimCount
  zeroH :=
    let a := r.zeroToken e
    let d := r.tokenBase
    assemble r.cap (d*(d*d)) r.stages (fun _ => (a + d*a) + d*d*a)
  zeroD := assemble r.cap r.tokenBase r.stages (fun _ => r.zeroToken e)
  count := r.count
  accept := r.accepts e
  response := r.response e
  projection := r.projection e u

def threshold := min (16384^(r.length / (128*r.stages))) r.cap

variable {r e u} {p : CodePair} {J s L : ℕ} {G : QueryNetwork p J s L}

-- uses: seed_exact rankSeed_exact
theorem response_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D)
    (i : Fin J) (k : Fin (G.count i)) (z : G.Token) :
    r.response e i k (G.tokenNumbers e u z) =
      (G.tokenNumbers e u (recordY (G.localX i k) z)).val := by
  unfold response
  apply rankSeed_exact h hd
  intro t b l j
  rw [h.width, ← Fin.sum_univ_eq_sum_range]
  change _ = ∑ a, G.localX i k t j a * z t b l a
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [h.localX i k t j a,seed_exact e u h.shape hd z t b l a]

-- uses: seed_exact rankSeed_exact claim_exact unit_exact
theorem projection_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D)
    (i : Fin J) (d : G.Digits) (k : Fin (16384^(p.r*J))) (z y : G.Token) :
    r.projection e u i (G.digitNumbers e u d) k (G.tokenNumbers e u z) (G.tokenNumbers e u y) =
      (G.tokenNumbers e u (projectRecord (G.u (G.tag d) i) (G.v (G.tag d) i)
        ((G.claimNumbers e).symm k i) z y)).val := by
  unfold projection
  apply rankSeed_exact h hd
  intro t b l j
  let c := (G.claimNumbers e).symm k
  have hc := claim_exact h hd c i t
  dsimp only [c] at hc
  rw [Equiv.apply_symm_apply] at hc
  have hu : (∑ q ∈ Finset.range r.width, r.u (G.digitNumbers e u d) i t q *
        r.seed e (G.tokenNumbers e u y) t (u b) l q) =
      dotProduct (G.u (G.tag d) i t) (y t b l) := by
    rw [h.width,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [h.u d i t q, seed_exact e u h.shape hd y t b l q]
  have hz := seed_exact e u h.shape hd z t b l (0 : Fin (s+1))
  rw [Fin.val_zero] at hz
  simp only [projectRecord, hz,seed_exact e u h.shape hd z t b l j,unit_exact,hu,h.v d i t j,hc,
    Fin.val_eq_zero_iff]

-- uses: response_exact projection_exact accepts_exact rankSeed_exact assemble_exact bases sizes
theorem rowData_exact [NeZero J] (h : Fits r G e u) (hd : 1 < G.D) :
    (r.rowData e u).Fits G e u ∧ r.threshold = 16384^(p.r/(128*J)) := by
  have hs := sizes h.shape hd
  obtain ⟨_,_,_,hb,_,hc⟩ := bases h.shape hd
  have hz : r.zeroToken e = (G.tokenNumbers e u 0).val :=
    rankSeed_exact h hd 0 _ (fun _ _ _ _ => rfl)
  have hh : r.hist = G.hsize := by
    rw [hist,hb,h.stages]; exact min_eq_left hs.history
  have ht : r.digits = G.dsize := by
    rw [digits,hb,h.stages]; exact min_eq_left hs.digits
  refine ⟨⟨h.stages,hb,hh,ht,hc,?_,?_,h.count,accepts_exact h hd,response_exact h hd,
    projection_exact h hd⟩,?_⟩
  · simp only [rowData,hz,hb,h.stages]
    let a := G.tokenNumbers e u
    apply assemble_exact (Index.pair a (Index.pair a a)) hs.history 0
    intro i
    rfl
  · simp only [rowData,hz,hb,h.stages]
    apply assemble_exact (G.tokenNumbers e u) hs.digits 0
    intro i
    rfl
  · rw [threshold,h.length,h.stages]
    exact min_eq_left ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans hs.single)

namespace Computable
variable {d : Word → RawFields} (h : Computable e d) {w : Word → Word} (hw : w ∈ FP)
  {i k x z y : Word → ℕ}
include h hw

set_option maxHeartbeats 1500000 in
-- uses: rankSeed_fp seed_fp FFE.ScalarFP.sum FFE.ScalarFP.binary
theorem response_fp (hi : UnaryFn i) (hk : UnaryFn k) (hz : UnaryFn z) :
    UnaryFn (fun a => (d (w a)).response e (i a) (k a) (z a)) := by
  unfold response
  apply h.shape.rankSeed_fp hw e
  intro q t b l j hq ht hb hl hj
  have v := mem_FP_comp hq hw
  have p := mem_FP_comp Cobham.fstBlock_mem_FP v
  have a := h.localX p (hi.comp hq).lift (hk.comp hq).lift ht.lift hj.lift UnaryFn.index
  have y := h.shape.seed_fp p e (hz.comp hq).lift ht.lift hb.lift hl.lift UnaryFn.index
  apply ScalarFP.sum (h.width.comp v)
  exact ScalarFP.binary (· * ·) a y

set_option maxHeartbeats 1500000 in
-- uses: rankSeed_fp seed_fp unit_fp claim_fp FFE.ScalarFP.ite FFE.ScalarFP.sum FFE.ScalarFP.binary
theorem projection_fp (u : CodeFieldˣ ≃ Fin 16383)
    (hi : UnaryFn i) (hx : UnaryFn x) (hk : UnaryFn k) (hz : UnaryFn z) (hy : UnaryFn y) :
    UnaryFn (fun a => (d (w a)).projection e u (i a) (x a) (k a) (z a) (y a)) := by
  unfold projection
  apply h.shape.rankSeed_fp hw e
  intro q t b l j hq ht hb hl hj
  have v := mem_FP_comp hq hw
  have p := mem_FP_comp Cobham.fstBlock_mem_FP v
  have i' := hi.comp hq
  have x' := hx.comp hq
  have a := h.shape.seed_fp v e (hz.comp hq) ht hb hl (UnaryFn.const 0)
  have c := h.shape.claim_fp v e (hk.comp hq) i' ht
  have z' := h.shape.seed_fp v e (hz.comp hq) ht hb hl hj
  have y' := h.shape.seed_fp p e (hy.comp hq).lift ht.lift hb.lift hl.lift UnaryFn.index
  have u' : ScalarFP e (fun s => (d (w (q (pairFst s)))).u
      (x (q (pairFst s))) (i (q (pairFst s))) (t (pairFst s)) (pairSnd s).length) :=
    h.u p x'.lift i'.lift ht.lift UnaryFn.index
  have v' : ScalarFP e (fun s => (d (w (q s))).v (x (q s)) (i (q s)) (t s) (j s)) :=
    h.v v x' i' ht hj
  have dot := ScalarFP.sum (f := fun s j =>
      (d (w (q s))).u (x (q s)) (i (q s)) (t s) j *
        (d (w (q s))).seed e (y (q s)) (t s) (b s) (l s) j)
    (h.width.comp v) (ScalarFP.binary (· * ·) u' y')
  have error := ScalarFP.binary (· - ·) dot (ScalarFP.binary (· * ·) c a)
  have first := ScalarFP.binary (· + ·) a
    (ScalarFP.binary (· * ·) (unit_fp e u hb) error)
  have rest := ScalarFP.binary (· - ·) z' (ScalarFP.binary (· * ·) a v')
  exact ScalarFP.ite (FPPred.eq hj (UnaryFn.const 0)) first rest

set_option maxHeartbeats 1500000 in
omit hw in
-- uses: response_fp projection_fp accepts_fp rankSeed_fp assemble_fp bases_fp
theorem rowData_fp (u : CodeFieldˣ ≃ Fin 16383) :
    RowData.Computable (fun w => (d w).rowData e u) ∧ UnaryFn (fun w => (d w).threshold) := by
  obtain ⟨_,_,_,b,_,k⟩ := h.shape.bases_fp id_mem_FP
  have z : UnaryFn (fun w => (d w).zeroToken e) := by
    unfold zeroToken
    apply h.shape.rankSeed_fp id_mem_FP e
    intro q t a i j _ _ _ _ _
    exact ScalarFP.const e 0
  have d₃ := b.mul (b.mul b)
  have a := (z.add (b.mul z)).add ((b.mul b).mul z)
  have H := d₃.powMin h.stages h.cap
  have D := b.powMin h.stages h.cap
  have Hz := assemble_fp (a := fun w _ =>
    ((d w).zeroToken e + (d w).tokenBase * (d w).zeroToken e) +
      (d w).tokenBase * (d w).tokenBase * (d w).zeroToken e) h.cap d₃ h.stages a.lift
  have Dz := assemble_fp (a := fun w _ => (d w).zeroToken e) h.cap b h.stages z.lift
  have threshold := (UnaryFn.const 16384).powMin
    (h.length.div ((UnaryFn.const 128).mul h.stages)) h.cap
  refine ⟨⟨h.stages,b,H,D,k,Hz,Dz,h.count,?_,?_,?_⟩,threshold⟩
  · intro q t hq ht
    exact h.accepts_fp hq ht
  · intro q i k a hq hi hk ha
    exact h.response_fp hq hi hk ha
  · intro q i t k a b hq hi ht hk ha hb
    exact h.projection_fp hq u hi ht hk ha hb

end Computable
end SantaClaus.QueryNetwork.RawFields
