import SantaClaus.Algorithm.Submodular.ValueProgram
import SantaClaus.Algorithm.Trail
import SantaClaus.Algorithm.Augment

/-! Exchange graph on singleton data with a separate capped bundle valuation. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

def sigma : ℚ := 1 / 512

structure SMExchangeInput where
  projection : ExchangeInput
  raw : Fin projection.I.n → SMValuation projection.I.m
  target : ℚ
  target_pos : 0 < target
  bits : ℕ
  bits_le : ∀ i S, (ratBits (raw i S)).length ≤ bits
  singleton : ∀ i g, projection.I.v i g = ((raw i).capAt target target_pos) {g}

abbrev Agent (s : SMExchangeInput) := Fin s.projection.I.n
abbrev Good (s : SMExchangeInput) := Fin s.projection.I.m
abbrev Trail (s : SMExchangeInput) := TrailSC s.projection

def SMExchangeInput.valuation (s : SMExchangeInput) (i : Agent s) : SMValuation s.projection.I.m :=
  (s.raw i).capAt s.target s.target_pos

def SMExchangeInput.rawInstance (s : SMExchangeInput) : SMInst where
  n := s.projection.I.n
  m := s.projection.I.m
  B := s.bits
  hn := s.projection.I.hn
  valuation := s.raw
  bits_le := s.bits_le

def SMExchangeInput.word (s : SMExchangeInput) : Word :=
  pack [exchangeBits s.projection, ratBits s.target]

def SMExchangeInput.delta (s : SMExchangeInput) : ℚ :=
  1 / (lossSC s.projection.I.n s.projection.h : ℚ)

def SMExchangeInput.kappa (s : SMExchangeInput) : ℕ :=
  congestionSC s.projection.I.n s.projection.h

def SMExchangeInput.nu (s : SMExchangeInput) : ℕ :=
  (s.projection.R.card + 1) / 2

def SMExchangeInput.small (s : SMExchangeInput) (i : Agent s) : Finset (Good s) :=
  Finset.univ.filter (fun g => 0 < s.projection.I.v i g ∧ s.projection.I.v i g < s.delta)

def SMExchangeInput.augmentationFails (s : SMExchangeInput) : Prop :=
  ¬ ∃ p, Augment.Free s.projection p

def trailFirstGoods {s : SMExchangeInput} (p : List (Trail s)) (i : Agent s) :
    Finset (Good s) :=
  ((p.filter (fun t => t.1 = i)).filterMap (fun t => t.2.head?)).toFinset

def trailLoad {s : SMExchangeInput} (p : List (Trail s)) (g : Good s) : ℕ :=
  (p.filter (fun t => g ∈ t.2)).length

def ownerLoad {s : SMExchangeInput} (p : List (Trail s)) (i : Agent s) : ℕ :=
  (p.filter (fun t => ∃ g ∈ t.2, s.projection.M g = some i)).length

-- uses: smallTrail
theorem trailFirstGoods_subset {s : SMExchangeInput} {X : Finset (Agent s)}
    (paths : List (Trail s)) (hpaths : ∀ p ∈ paths, smallTrail s.projection X p)
    (i : Agent s) : trailFirstGoods paths i ⊆ s.small i := by
  intro g hg
  obtain ⟨p, hp, hfirst⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hg)
  obtain ⟨hmem, hi⟩ := List.mem_filter.mp hp
  have hi' : p.1 = i := of_decide_eq_true hi
  obtain ⟨k, ks, hk, hp, hs, _⟩ := (hpaths p hmem).2.2
  have hkg : k = g := by simpa [hk] using hfirst
  rw [hi', hkg] at hp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hs⟩

theorem ownerLoad_of_match {s : SMExchangeInput} (paths : List (Trail s))
    (i : Agent s) (g : Good s) (h : s.projection.M g = some i) :
    ownerLoad paths i = trailLoad paths g := by
  have he : (fun p : Trail s => decide (∃ k ∈ p.2, s.projection.M k = some i)) =
      (fun p => decide (g ∈ p.2)) := by
    funext p
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨k, hk, hm⟩
      rwa [← s.projection.single i k g hm h]
    · intro hg
      exact ⟨g, hg, h⟩
  simp only [ownerLoad, trailLoad, he]

structure SMExchange (s : SMExchangeInput) where
  initial : List (Trail s)
  endpoints : Finset (Agent s)
  active : Finset (Agent s)
  paths : List (Trail s)
  initial_legal : initialSC s.projection initial
  terminal : ∀ t ∈ initial, ∃ i ∈ endpoints, bigTrail s.projection t.1 t.2 (some i)
  terminal_exact : ∀ i ∈ endpoints, ∃ t ∈ initial, bigTrail s.projection t.1 t.2 (some i)
  endpoints_subset : endpoints ⊆ active
  uncovered_exact : active ∩ s.projection.R = endpoints ∩ s.projection.R
  eligible : active ⊆ Augment.Owners s.projection.M ∪ s.projection.R
  paths_legal : ∀ t ∈ paths, smallTrail s.projection active t
  path_value : ∀ i ∈ active, sigma / 2 ≤ s.valuation i (trailFirstGoods paths i)
  good_capacity : ∀ g, trailLoad paths g ≤ s.kappa
  owner_capacity : ∀ i, ownerLoad paths i ≤ s.kappa

def SMExchange.word {s : SMExchangeInput} (e : SMExchange s) : Word :=
  pack [pack (e.initial.map (trailBits s.projection)), setBitsSC e.endpoints,
    setBitsSC e.active, pack (e.paths.map (trailBits s.projection))]

end SantaClaus.Submodular
