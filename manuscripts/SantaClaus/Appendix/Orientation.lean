import SantaClaus.Appendix.Components

/-! A single conditional lottery of uniform vertices produces the partial allocation. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

abbrev ComponentChoice {m : ℕ} (x y : BranchSizes m) :=
  (g : Fin m) → Fin (x g + 1) ⊕ Fin (y g + 1)

def orientedGoods {m : ℕ} {x y : BranchSizes m} (B : Finset (Fin m))
    (c : ComponentChoice x y) : Finset (Fin m) :=
  B.filter fun g => (c g).isRight

/-- The auxiliary uniform choices outside B are ignored. -/
def orientationMass {m : ℕ} (x y : BranchSizes m) (B S : Finset (Fin m)) : ℝ≥0∞ :=
  ((Finset.univ.filter fun c : ComponentChoice x y => orientedGoods B c = S).card : ℝ≥0∞) /
    Fintype.card (ComponentChoice x y)

def exchangeSides {m : ℕ} (x y : BranchSizes m) :
    ComponentChoice x y ≃ ComponentChoice y x :=
  Equiv.piCongrRight fun _ => Equiv.sumComm _ _

theorem orientedGoods_exchange {m : ℕ} {x y : BranchSizes m} (B : Finset (Fin m))
    (c : ComponentChoice x y) : orientedGoods B (exchangeSides x y c) =
      B \ orientedGoods B c := by
  ext g
  rw [Finset.mem_sdiff, orientedGoods, orientedGoods, Finset.mem_filter, Finset.mem_filter]
  change (g ∈ B ∧ (Sum.swap (c g)).isRight = true) ↔ _
  cases c g <;> simp

-- uses: orientedGoods_exchange
theorem orientationMass_exchange {m : ℕ} (x y : BranchSizes m) (B S : Finset (Fin m))
    (hs : S ⊆ B) : orientationMass x y B S = orientationMass y x B (B \ S) := by
  unfold orientationMass
  rw [Fintype.card_congr (exchangeSides x y)]
  congr 2
  apply Finset.card_nbij' (exchangeSides x y) (exchangeSides y x)
  · intro c hc
    have h := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [orientedGoods_exchange, h]⟩
  · intro c hc
    have h := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [orientedGoods_exchange, h, Finset.sdiff_sdiff_eq_self hs]⟩
  · intro c _
    exact (exchangeSides x y).symm_apply_apply c
  · intro c _
    exact (exchangeSides x y).apply_symm_apply c

/-- A finite list indexed by vertices of the truncated component. The root
corresponds to no allocation. A vertex below a root edge receives that color. -/
def branchTickets {I : Inst} (ω : Labeling I) (d : ℕ) (g : Fin I.m) (i : Fin I.n) : ℕ :=
  if g ∈ ω (edgeAt i 1) then visits g d (colorStep i) (Finset.univ.erase i) ∅ ω else 0

def ticketList {I : Inst} (ω : Labeling I) (d : ℕ) (g : Fin I.m) : List (Option (Fin I.n)) :=
  none :: (List.ofFn fun i => List.replicate (branchTickets ω d g i) (some i)).flatten

abbrev TicketVector {I : Inst} (ω : Labeling I) (d : ℕ) :=
  (g : Fin I.m) → Fin (ticketList ω d g).length

def ticketAllocation {I : Inst} {ω : Labeling I} {d : ℕ} (t : TicketVector ω d) : Alloc I :=
  fun g => (ticketList ω d g).get (t g)

def ticketMass {I : Inst} (ω : Labeling I) (d : ℕ) (i : Fin I.n) (S : Finset (Fin I.m)) : ℝ≥0∞ :=
  ((Finset.univ.filter fun t : TicketVector ω d => received I (ticketAllocation t) i = S).card : ℝ≥0∞) /
    Fintype.card (TicketVector ω d)

-- uses: visits_insert
theorem ticketList_length {I : Inst} (ω : Labeling I) (d : ℕ) (g : Fin I.m) :
    (ticketList ω d g).length = visits g (d+1) 1 Finset.univ ∅ ω := by
  simp only [ticketList, List.length_cons, List.length_flatten, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply, List.length_replicate]
  rw [visits, add_comm _ 1]
  have he : (prefixKept g ∅).indicator (fun _ => (1:ℕ)) ω = 1 := by simp [prefixKept]
  rw [he]
  apply congrArg (1 + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [visits_insert, mul_one, branchTickets]

theorem ticketList_count {I : Inst} (ω : Labeling I) (d : ℕ) (g : Fin I.m) (i : Fin I.n) :
    (ticketList ω d g).count (some i) = branchTickets ω d g i := by
  simp [ticketList, List.count_flatten, List.map_ofFn, List.sum_ofFn, List.count_replicate]

-- uses: ticketList_count
theorem ticketAllocation_feasible {I : Inst} {ω : Labeling I} {d : ℕ} (t : TicketVector ω d) (i : Fin I.n) :
    received I (ticketAllocation t) i ⊆ rootRequests I ω i := by
  intro g hg
  have ht := (Finset.mem_filter.mp hg).2
  have hx : some i ∈ ticketList ω d g := ht ▸ List.get_mem (ticketList ω d g) (t g)
  change g ∈ ω (edgeAt i 1)
  by_contra hn
  apply (List.count_eq_zero.mp _ ) hx
  rw [ticketList_count, branchTickets, ite_eq_right hn]

theorem card_get_eq_count {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    Fintype.card {j : Fin l.length // l.get j = a} = l.count a := by
  have count (n : ℕ) (f : Fin n → α) :
      (∑ j, if f j = a then 1 else 0) = (List.ofFn f).count a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ, List.ofFn_succ, ih]
      by_cases h : f 0 = a <;> simp [h, Nat.add_comm]
  rw [Fintype.card_subtype, Finset.card_filter, count _ l.get, List.ofFn_get]

theorem splitChoices {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (x y : ℕ)
    (h : Fintype.card α = x + y) (hp : Fintype.card {a // p a} = y) :
    ∃ e : α ≃ Fin x ⊕ Fin y, ∀ a, (e a).isRight = true ↔ p a := by
  have hn : Fintype.card {a // ¬p a} = x := by
    rw [Fintype.card_subtype_compl, h, hp, Nat.add_sub_cancel]
  let l := Fintype.equivOfCardEq (hn.trans (Fintype.card_fin x).symm)
  let r := Fintype.equivOfCardEq (hp.trans (Fintype.card_fin y).symm)
  let s := Equiv.sumCompl p
  refine ⟨s.symm.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr l r)), ?_⟩
  intro a
  obtain ⟨b,rfl⟩ := s.surjective a
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases b with
  | inl u => exact iff_of_true rfl u.property
  | inr u => exact iff_of_false (by simp) u.property

-- uses: ticketList_length ticketList_count card_get_eq_count splitChoices stoppedCuts splitVisits
theorem splitTickets {I : Inst} {ω : Labeling I} {d : ℕ} {i : Fin I.n} {g : Fin I.m}
    (hg : g ∈ rootRequests I ω i)
    (hs : visits g (d+2) 1 Finset.univ ∅ ω = visits g (d+1) 1 Finset.univ ∅ ω) :
    ∃ e : Fin (ticketList ω d g).length ≃
        Fin (sideSize ω i 1 g + 1) ⊕ Fin (sideSize ω i (colorStep i) g + 1),
      ∀ j, (e j).isRight = true ↔ (ticketList ω d g).get j = some i := by
  change g ∈ ω (edgeAt i 1) at hg
  obtain ⟨hl,hr⟩ := stoppedCuts hg hs
  apply splitChoices (fun j => (ticketList ω d g).get j = some i)
  · rw [Fintype.card_fin, ticketList_length, hl, hr, splitVisits hg d]
  · rw [card_get_eq_count, ticketList_count, branchTickets, ite_eq_left hg, hr]

/-- Exchange only coordinates in B. The other goods may have different numbers
of auxiliary choices in the two product spaces. -/
theorem switchRequested {m : ℕ} (X Y : Fin m → Type) (B : Finset (Fin m))
    (e : ∀ g ∈ B, X g ≃ Y g) :
    ∃ f : ((∀ g, X g) × (∀ g, Y g)) → ((∀ g, X g) × (∀ g, Y g)),
      Function.Involutive f ∧ ∀ z, ∀ g, ∀ h : g ∈ B, (f z).2 g = e g h (z.1 g) := by
  let f := fun (z : (∀ g, X g) × (∀ g, Y g)) =>
    ((fun g => if h : g ∈ B then (e g h).symm (z.2 g) else z.1 g),
      fun g => if h : g ∈ B then e g h (z.1 g) else z.2 g)
  refine ⟨f, ?_, fun z g h => by simp [f, h]⟩
  intro z
  apply Prod.ext <;> funext g <;> by_cases hg : g ∈ B <;> simp [f,hg]

theorem uniformEventExchange {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (s : Finset X) (t : Finset Y) (f : X × Y → X × Y)
    (hf : Function.Involutive f) (he : ∀ z, z.1 ∈ s ↔ (f z).2 ∈ t) :
    (s.card : ℝ≥0∞) / Fintype.card X = (t.card : ℝ≥0∞) / Fintype.card Y := by
  have heq : (s ×ˢ (Finset.univ : Finset Y)).card = ((Finset.univ : Finset X) ×ˢ t).card := by
    apply Finset.card_nbij' f f
    · intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(he _).mp (Finset.mem_product.mp hz).1⟩
    · intro z hz
      exact Finset.mem_product.mpr ⟨(he (f z)).mpr (by rw [hf]; exact (Finset.mem_product.mp hz).2),
        Finset.mem_univ _⟩
    · exact fun z _ => hf z
    · exact fun z _ => hf z
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ, Nat.mul_comm] at heq
  rw [ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness)]
  exact_mod_cast heq

/-- One vector of independent uniform vertex indices yields all agents'
bundles simultaneously. Its projection to each agent is the cut-side lottery. -/
-- uses: ticketAllocation_feasible splitTickets switchRequested uniformEventExchange
theorem ticketMass_eq {I : Inst} {ω : Labeling I} {d : ℕ}
    (hs : ∀ g : Fin I.m, visits g (d+2) 1 Finset.univ ∅ ω =
      visits g (d+1) 1 Finset.univ ∅ ω) (i : Fin I.n) (S : Finset (Fin I.m)) :
    ticketMass ω d i S = orientationMass (sideSize ω i 1) (sideSize ω i (colorStep i))
      (rootRequests I ω i) S := by
  let B := rootRequests I ω i
  let X := fun g => Fin (ticketList ω d g).length
  let Y := fun g => Fin (sideSize ω i 1 g + 1) ⊕ Fin (sideSize ω i (colorStep i) g + 1)
  have hc : ∀ g ∈ B, ∃ e : X g ≃ Y g,
      ∀ j, (e j).isRight = true ↔ (ticketList ω d g).get j = some i :=
    fun g hg => splitTickets hg (hs g)
  choose e he using hc
  obtain ⟨f,hf,ht⟩ := switchRequested X Y B e
  have hX : Nonempty (TicketVector ω d) :=
    ⟨fun g => ⟨0,by simp [ticketList]⟩⟩
  have hY : Nonempty (ComponentChoice (sideSize ω i 1) (sideSize ω i (colorStep i))) :=
    ⟨fun _ => .inl 0⟩
  unfold ticketMass orientationMass
  apply uniformEventExchange _ _ f hf
  intro z
  have hm : received I (ticketAllocation (ω:=ω) (d:=d) z.1) i =
      orientedGoods (x:=sideSize ω i 1) (y:=sideSize ω i (colorStep i)) B (f z).2 := by
    ext g
    by_cases hg : g ∈ B
    · rw [orientedGoods, Finset.mem_filter, ht z g hg, he g hg]
      rw [received, Finset.mem_filter, and_iff_right (Finset.mem_univ _), and_iff_right hg]
      rfl
    · have hn : g ∉ received I (ticketAllocation (ω:=ω) (d:=d) z.1) i :=
        fun h => hg (ticketAllocation_feasible _ _ h)
      simp [hn,orientedGoods,hg]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm, B]

end
end SantaClaus
