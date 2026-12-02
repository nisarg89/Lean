import FairDivision.Topology.AAK.CyclicPrismSelection
import FairDivision.Topology.AAK.SuspensionAlphaAction
import FairDivision.Topology.AAK.SuspensionAlphaBoundary
import FairDivision.Topology.Chain.OrderedPrismPath

/-!
# Cyclic prism obstruction for cake paths

The source recurrence runs on the `N`-fold cyclic join. The target is the
suspension of the `D`-fold join, so the degree-`D` prism has lists that are too
long to survive normalization. For `D < N`, the common mesh supplies the entire
relative Dold sequence through that vanishing term.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Topology.AAK.CyclicPrismObstruction

open Dvoretzky Dvoretzky.Dold
open FairDivision.Topology.AAK FairDivision.Topology.Chain
open FairDivision.Topology.AAK.CyclicPrismSelection ZeroFreeBipyramid
open scoped BigOperators Classical

variable (p N D : ℕ) [Fact p.Prime]

local instance : AddCommGroup (SuspensionRelativeChains.NonemptyBase (ZMod p) D p) :=
  SuspensionRelativeChains.nonemptyCanonicalAddCommGroup (R := ZMod p) (D := D) (p := p)

private abbrev Cₛ := Chain (ZMod p) (SourceSpace p N)
private abbrev T := SuspensionRelativeChains.Relative (ZMod p) D p

local instance : Neg (T p D) := (inferInstance : AddCommGroup (T p D)).toNeg
local instance : Sub (T p D) := (inferInstance : AddCommGroup (T p D)).toSub

private abbrev generator : Module.End (ZMod p) (T p D) :=
  SuspensionRelativeChains.generator (R := ZMod p) (D := D) (p := p)

private abbrev targetOp (k : ℕ) : Module.End (ZMod p) (T p D) :=
  altOp (normOp (generator p D) p) (1 - generator p D) k

/-- Finite prism data produced by the common time grid and source subdivision. -/
structure Data where
  steps : ℕ
  subdivisions : ℕ
  sel : Fin (steps + 1) → SourceSpace p N → TargetVertex p D
  south : ∀ x ∈ GroupJoin (Multiplicative (ZMod p)) N, sel 0 x = pole false
  north : ∀ x ∈ GroupJoin (Multiplicative (ZMod p)) N, sel (Fin.last steps) x = pole true
  equivariant : ∀ j g x, x ∈ GroupJoin (Multiplicative (ZMod p)) N →
    sel j (joinAct g x) = suspensionTranslate (-g.toAdd) (sel j x)
  good : ∀ k ≤ D, ∀ l ∈ (fineChain p N subdivisions k).support,
    l.length = k + 1 ∧ (∀ x ∈ l, x ∈ GroupJoin (Multiplicative (ZMod p)) N) ∧
    ∀ j : Fin steps, PrismFace p N D (sel j.castSucc) (sel j.succ) l

variable {p N D}

private def prismMap (d : Data p N D) : Cₛ p N →ₗ[ZMod p] T p D :=
  SuspensionRelativeChains.alpha ∘ₗ prismPath d.sel

private theorem prismPath_compatible (d : Data p N D) (k : ℕ) (hk : k ≤ D) :
    prismPath d.sel (fineChain p N d.subdivisions k) ∈
      Finsupp.supported (ZMod p) (ZMod p)
        {l : List (TargetVertex p D) | SuspensionRelativeChains.Compatible l} := by
  simp only [prismPath, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j _
  apply map_mem_supported (prism (d.sel j.castSucc) (d.sel j.succ)) _ ?_
    (show fineChain p N d.subdivisions k ∈ Finsupp.supported (ZMod p) (ZMod p)
      {l : List (SourceSpace p N) | l ∈ (fineChain p N d.subdivisions k).support} from
        (Finsupp.mem_supported _ _).mpr (fun _ hl => hl))
  intro l hl
  rw [prism_single, one_smul]
  let face := (l.map (d.sel j.castSucc) ++ l.map (d.sel j.succ)).toFinset
  have hFace : face ∈ suspensionJoinComplex D (ZMod p) := (d.good k hk l hl).2.2 j
  have hPrism := prismList_supported_face (R := ZMod p)
    (d.sel j.castSucc) (d.sel j.succ) l face
    (fun x hx => List.mem_toFinset.mpr
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))
    (fun x hx => List.mem_toFinset.mpr
      (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))))
  exact Finsupp.supported_mono
    (fun _ hl => SuspensionRelativeChains.compatible_of_face hFace hl) hPrism

private theorem boundary_prismMap (d : Data p N D) (k : ℕ) (hk : k ≤ D) :
    SuspensionRelativeChains.boundary (prismMap d (fineChain p N d.subdivisions k)) +
      prismMap d (bd (fineChain p N d.subdivisions k)) =
    SuspensionRelativeChains.alpha (actL (d.sel (Fin.last d.steps))
      (fineChain p N d.subdivisions k)) -
    SuspensionRelativeChains.alpha (actL (d.sel 0) (fineChain p N d.subdivisions k)) := by
  change SuspensionRelativeChains.boundary
      (SuspensionRelativeChains.alpha (prismPath d.sel (fineChain p N d.subdivisions k))) +
    SuspensionRelativeChains.alpha (prismPath d.sel (bd (fineChain p N d.subdivisions k))) = _
  rw [SuspensionRelativeChains.boundary_alpha_of_supported _ (prismPath_compatible d k hk),
    ← map_add, bd_prismPath, map_sub]

private abbrev joinSupported :=
  Finsupp.supported (ZMod p) (ZMod p)
    {l : List (SourceSpace p N) | ∀ x ∈ l, x ∈ GroupJoin (Multiplicative (ZMod p)) N}

private theorem prismMap_Td (d : Data p N D) {c : Cₛ p N} (hc : c ∈ joinSupported (p := p) (N := N)) :
    prismMap d (Td p c) = generator p D (prismMap d c) := by
  change SuspensionRelativeChains.alpha (prismPath d.sel (actL (joinAct (gen p)) c)) = _
  rw [prismPath_naturality_on_supported (joinAct (gen p))
    (suspensionTranslate (-1 : ZMod p)) d.sel
    (fun j x hx => by simpa [gen] using d.equivariant j (gen p) x hx) hc]
  exact SuspensionRelativeChains.alpha_translate _

private theorem prismMap_Td_pow (d : Data p N D) (i : ℕ) {c : Cₛ p N}
    (hc : c ∈ joinSupported (p := p) (N := N)) :
    prismMap d (((Td (N := N) p)^i) c) = ((generator p D)^i) (prismMap d c) := by
  have hmem : ∀ i : ℕ, ((Td (N := N) p)^i) c ∈ joinSupported (p := p) (N := N) := by
    intro i
    induction i with
    | zero => simpa using hc
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply]
      apply Td_mem_supported (N := N) p
        (s := {l : List (SourceSpace p N) | ∀ x ∈ l, x ∈ GroupJoin (Multiplicative (ZMod p)) N}) ?_ ih
      intro l hl x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact joinAct_mem _ (hl y hy)
  induction i with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, prismMap_Td d (hmem i), ih,
      pow_succ', Module.End.mul_apply]

private theorem prismMap_rho (d : Data p N D) (k : ℕ) {c : Cₛ p N}
    (hc : c ∈ joinSupported (p := p) (N := N)) :
    prismMap d (rho p k c) = targetOp p D k (prismMap d c) := by
  unfold rho targetOp altOp
  split_ifs
  · simp only [normOp_apply, map_sum]
    exact Finset.sum_congr rfl (fun i _ => prismMap_Td_pow d i hc)
  · simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    rw [prismMap_Td d hc]

private theorem fineChain_boundary_succ (r k : ℕ) :
    bd (fineChain p N r (k + 1)) = rho p k (fineChain p N r k) := by
  change bd (((sd : Module.End (ZMod p) (Cₛ p N))^r) (cseq (N := N) p (k + 1))) = _
  calc
    _ = ((sd : Module.End (ZMod p) (Cₛ p N))^r) (bd (cseq (N := N) p (k + 1))) := by
      simpa only [Module.End.mul_apply] using
        LinearMap.congr_fun (commute_bd_sdPow (N := N) p r).eq (cseq (N := N) p (k + 1))
    _ = ((sd : Module.End (ZMod p) (Cₛ p N))^r) (rho p k (cseq (N := N) p k)) := by
      rw [bd_cseq_succ]
    _ = _ := by
      simpa only [fineChain, Module.End.mul_apply] using
        LinearMap.congr_fun (commute_sd_rho (N := N) p k r).eq (cseq (N := N) p k)

private theorem fineChain_zero (r : ℕ) :
    fineChain p N r 0 = Finsupp.single [vtxPt N 0 (1 : Multiplicative (ZMod p))] 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (sd^(r + 1)) (cseq p 0) = _
    rw [pow_succ', Module.End.mul_apply]
    change sd (fineChain p N r 0) = _
    rw [ih, sd_single, one_smul, sdList_cons]
    simp [bary, bdList_cons, sd_single, sdList_nil]

private theorem endpoint_zero (d : Data p N D) (k : ℕ) (hk : k ≤ D)
    (f : SourceSpace p N → TargetVertex p D) (b : Bool)
    (hf : ∀ x ∈ GroupJoin (Multiplicative (ZMod p)) N, f x = pole b)
    (hb : b = true ∨ 0 < k) :
    (SuspensionRelativeChains.alpha (R := ZMod p) (D := D) (p := p))
      (actL f (fineChain p N d.subdivisions k)) = 0 := by
  apply eq_on_supported (M := T p D)
    ((SuspensionRelativeChains.alpha (R := ZMod p) (D := D) (p := p)).comp (actL f))
    (0 : Cₛ p N →ₗ[ZMod p] T p D) ?_
    (show fineChain p N d.subdivisions k ∈ Finsupp.supported (ZMod p) (ZMod p)
      {l : List (SourceSpace p N) | l ∈ (fineChain p N d.subdivisions k).support} from
      (Finsupp.mem_supported _ _).mpr (fun _ hl => hl))
  intro l hl
  obtain ⟨hLen, hJoin, _⟩ := d.good k hk l hl
  have hMap : l.map f = l.map (fun _ => pole b) :=
    List.map_congr_left (fun x hx => hf x (hJoin x hx))
  simp only [LinearMap.comp_apply, actL_single, LinearMap.zero_apply, hMap]
  cases l with
  | nil => exact SuspensionRelativeChains.alpha_empty
  | cons x l =>
    cases l with
    | nil =>
      have hb' : b = true := hb.resolve_right (by simp at hLen; omega)
      subst b
      exact SuspensionRelativeChains.alpha_north_singleton
    | cons y l =>
      simp only [List.map_cons, SuspensionRelativeChains.alpha_single, one_smul,
        SuspensionRelativeChains.rawAlphaList_two_poles, map_zero]

private theorem boundary_prism_first (d : Data p N D) (hDN : D < N) :
    SuspensionRelativeChains.boundary (prismMap d (fineChain p N d.subdivisions 0)) =
      -SuspensionRelativeChains.southPole := by
  have h := boundary_prismMap d 0 (Nat.zero_le D)
  have hFirst : bd (fineChain p N d.subdivisions 0) = Finsupp.single [] 1 := by
    rw [fineChain_zero]
    simp [bdList_cons]
  have hEmpty : prismMap d (Finsupp.single [] (1 : ZMod p)) = 0 := by
    simp only [prismMap, LinearMap.comp_apply, prismPath, LinearMap.sum_apply,
      prism_nil, Finset.sum_const_zero, map_zero]
  have hSouth : SuspensionRelativeChains.alpha (actL (d.sel 0) (fineChain p N d.subdivisions 0)) =
      SuspensionRelativeChains.southPole := by
    rw [fineChain_zero, actL_single]
    have hV : VList N 0 [vtxPt N 0 (1 : Multiplicative (ZMod p))] := ⟨fun _ => 1, by simp⟩
    have hJ := hV.hull_subset (Nat.zero_lt_of_lt hDN)
      (mem_hull_of_mem (List.mem_singleton_self _))
    rw [List.map_singleton, d.south _ hJ]
    exact SuspensionRelativeChains.alpha_south_singleton
  rw [hFirst, hEmpty, add_zero, endpoint_zero d 0 (Nat.zero_le D) _ true d.north (Or.inl rfl),
    hSouth, zero_sub] at h
  exact h

private theorem prism_last_zero (d : Data p N D) :
    prismMap d (fineChain p N d.subdivisions D) = 0 := by
  apply SuspensionRelativeChains.alpha_eq_zero_of_supported_length
  have hLen : fineChain p N d.subdivisions D ∈ Finsupp.supported (ZMod p) (ZMod p)
      {l : List (SourceSpace p N) | l.length = D + 1} := by
    rw [Finsupp.mem_supported]
    intro l hl
    exact (d.good D le_rfl l hl).1
  exact Finsupp.supported_mono (fun l hl => by dsimp at hl ⊢; omega)
    (prismPath_supported_length d.sel (D + 1) hLen)

private def sequence (d : Data p N D) (k : ℕ) : T p D :=
  (-1 : ZMod p)^(k + 1) • prismMap d (fineChain p N d.subdivisions k)

private theorem sequence_first (d : Data p N D) (hDN : D < N) :
    SuspensionRelativeChains.boundary (sequence d 0) = SuspensionRelativeChains.southPole := by
  simp only [sequence, zero_add, pow_one, map_smul, boundary_prism_first d hDN]
  apply Prod.ext
  · apply Subtype.ext
    change (-1 : ZMod p) • ((-1 : ZMod p) •
      (0 : SuspensionRelativeChains.Base (ZMod p) D p)) = 0
    rw [smul_zero, smul_zero]
  · apply Prod.ext
    · apply Subtype.ext
      change (-1 : ZMod p) • ((-1 : ZMod p) •
        (0 : SuspensionRelativeChains.Base (ZMod p) D p)) = 0
      rw [smul_zero, smul_zero]
    · change (-1 : ZMod p) •
        -(SuspensionRelativeChains.empty : SuspensionRelativeChains.Base (ZMod p) D p) =
        SuspensionRelativeChains.empty
      exact (neg_smul_neg (1 : ZMod p)
        (SuspensionRelativeChains.empty : SuspensionRelativeChains.Base (ZMod p) D p)).trans
        (one_smul _ _)

private theorem sequence_boundary (d : Data p N D) (k : ℕ) (hk : k < D) :
    SuspensionRelativeChains.boundary (sequence d (k + 1)) = targetOp p D k (sequence d k) := by
  have h := boundary_prismMap d (k + 1) (by omega)
  rw [endpoint_zero d (k + 1) (by omega) _ true d.north (Or.inl rfl),
    endpoint_zero d (k + 1) (by omega) _ false d.south (Or.inr (by omega)),
    sub_zero, fineChain_boundary_succ] at h
  have hc : fineChain p N d.subdivisions k ∈ joinSupported (p := p) (N := N) := by
    rw [Finsupp.mem_supported]
    intro l hl
    exact (d.good k hk.le l hl).2.1
  rw [prismMap_rho d k hc] at h
  have hBoundary := eq_neg_of_add_eq_zero_left h
  simp only [sequence, map_smul]
  rw [hBoundary, smul_neg, ← neg_smul]
  congr 1
  rw [pow_succ]
  ring

/-- No compatible equivariant finite prism joins the two poles when `D < N`. -/
theorem impossible (hDN : D < N) (d : Data p N D) : False := by
  apply SuspensionRelativeChains.no_sequence (R := ZMod p) (D := D) (p := p)
    D (sequence d) (sequence_first d hDN) (fun k hk => sequence_boundary d k hk)
  simp [sequence, prism_last_zero]

/-- No equivariant continuous homotopy joins the poles of the suspended `D`-fold
cyclic join from the `N`-fold cyclic join when `D < N`. -/
theorem no_pole_homotopy (hDN : D < N)
    (H : C(unitInterval × Source p N, Target p D))
    (hSouth : ∀ x, H (0, x) = suspensionPole D (ZMod p) false)
    (hNorth : ∀ x, H (1, x) = suspensionPole D (ZMod p) true)
    (heq : ∀ g t x, H (t, sourceAct p N g x) =
      suspensionRelabel p D (-g.toAdd) (H (t, x))) : False := by
  obtain ⟨K, _, r, sel, hS, hN, hEq, hGood⟩ :=
    exists_fine_prism_selection p N D hDN H hSouth hNorth heq
  exact impossible hDN ⟨K, r, sel, hS, hN, hEq, hGood⟩


end FairDivision.Topology.AAK.CyclicPrismObstruction
