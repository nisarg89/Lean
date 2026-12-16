import SantaClaus.Gap.Network

/-! The common layered allocation and directed Steiner graph. Histories and digit
prefixes have full-length registers. Unused slots are zero on every path from
the root. The size counts include the unreachable labels. -/
noncomputable section
namespace SantaClaus.QueryNetwork

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)

abbrev Token (_ : QueryNetwork p J s P) := Seed p.r s
abbrev Digits := Fin J → G.Token
abbrev History := Fin J → G.Token × G.Token × G.Token
abbrev Leaf := G.Digits × G.Digits × G.Digits
abbrev Station := (Fin J × G.History) ⊕
  (Σ i : Fin J, G.History × G.Token × Fin (G.count i)) ⊕ (Fin J × G.History × G.Digits)
abbrev Gate := (Fin J × G.History × G.Token) ⊕ (G.History × G.Digits)
abbrev Vertex := G.Station ⊕ G.Gate ⊕ G.Leaf

def D := Nat.card G.Token
def stage (i : Fin J) (h : G.History) : G.Vertex := .inl (.inl (i,h))
def select (i : Fin J) (h : G.History) (a : G.Token) : G.Vertex := .inr (.inl (.inl (i,h,a)))
def choice (i : Fin J) (h : G.History) (a : G.Token) (x : Fin (G.count i)) : G.Vertex :=
  .inl (.inr (.inl ⟨i,h,a,x⟩))
def digits (i : Fin J) (h : G.History) (t : G.Digits) : G.Vertex := .inl (.inr (.inr (i,h,t)))
def query (h : G.History) (t : G.Digits) : G.Vertex := .inr (.inl (.inr (h,t)))
def leaf (z : G.Leaf) : G.Vertex := .inr (.inr z)

def level : G.Vertex → ℕ
  | .inl (.inl (i,_)) => 3*i.val
  | .inr (.inl (.inl (i,_,_))) => 3*i.val + 1
  | .inl (.inr (.inl ⟨i,_⟩)) => 3*i.val + 2
  | .inl (.inr (.inr (i,_,_))) => 3*J + i.val
  | .inr (.inl (.inr _)) => 4*J
  | .inr (.inr _) => 4*J+1

/-- Arc cost by destination, in units of D^(-2J). -/
def weight : G.Vertex → ℕ
  | .inl (.inr (.inl ⟨i,_⟩)) => G.D ^ (2*J - (2*i.val+1))
  | .inl (.inr (.inr (i,_,_))) => if i.val = 0 then 1 else 0
  | _ => 0

def terminal (h : G.History) (t : G.Digits) (c : Fin J → Symbols p.r) : G.Leaf :=
  (t, fun i => (h i).1, fun i => projectRecord (G.u (G.tag t) i) (G.v (G.tag t) i)
    (c i) (h i).2.1 (h i).2.2)

def alternative : G.Gate → G.Vertex → Prop
  | .inl (i,h,a), v => ∃ x, v = G.choice i h a x
  | .inr (h,t), v => ∃ c : Fin J → Symbols p.r,
    (∀ i, c i ∈ p.W) ∧ (∑ i, c i) = 0 ∧ v = G.leaf (G.terminal h t c)

theorem tokenCount : G.D = 16384 ^ (p.r * (16383 * (4 * (s+1)))) := by
  have hq : Nat.card CodeField = 16384 := GaloisField.card 2 14 (by decide)
  unfold D Token Seed Symbols
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_units, hq, ← pow_mul]
  congr 1
  ring

private theorem historyCount : Nat.card G.History = G.D ^ (3*J) := by
  unfold History
  rw [Nat.card_fun, Nat.card_fin, Nat.card_prod, Nat.card_prod, pow_mul]
  unfold D
  congr 1
  ring

private theorem digitCount : Nat.card G.Digits = G.D ^ J := by
  unfold Digits
  rw [Nat.card_fun, Nat.card_fin]
  rfl

theorem stationCount : Nat.card G.Station =
    J * G.D ^ (3*J) + ((∑ i, G.D ^ (3*J) * (G.D * G.count i)) + J * G.D ^ (4*J)) := by
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Digits := inferInstance
  unfold Station
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, G.historyCount, G.digitCount, ← pow_add,
    show 3*J + J = 4*J by omega]
  rfl

theorem gateCount : Nat.card G.Gate = J * G.D ^ (3*J+1) + G.D ^ (4*J) := by
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Digits := inferInstance
  unfold Gate
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, G.historyCount, G.digitCount,
    Nat.card_fin, ← pow_add, show 3*J + J = 4*J by omega, pow_succ]
  rfl

theorem leafCount : Nat.card G.Leaf = G.D ^ (3*J) := by
  unfold Leaf
  rw [Nat.card_prod, Nat.card_prod, G.digitCount, ← pow_add, ← pow_add]
  congr 1
  omega

variable [NeZero J]

def root : G.Vertex := G.stage 0 0

def state (k : ℕ) (h : G.History) : G.Vertex :=
  if hlt : k < J then G.stage ⟨k,hlt⟩ h else G.digits 0 h 0

def branch (k : ℕ) (h : G.History) (t : G.Digits) : G.Vertex :=
  if hlt : k < J then G.digits ⟨k,hlt⟩ h t else G.query h t

def outgoing : G.Station → G.Token → G.Vertex
  | .inl (i,h), a => G.select i h a
  | .inr (.inl ⟨i,h,a,x⟩), z =>
    G.state (i.val+1) (Function.update h i (a,z,recordY (G.localX i x) z))
  | .inr (.inr (i,h,t)), d => G.branch (i.val+1) h (Function.update t i d)

def edge : G.Vertex → G.Vertex → Prop
  | .inl o, v => ∃ z, v = G.outgoing o z
  | .inr (.inl g), v => G.alternative g v
  | .inr (.inr _), _ => False

def reached (R : G.Vertex → G.Vertex → Prop) (k : ℕ) :=
  {x | Relation.ReflTransGen R G.root x ∧ G.level x = k}

def InTree (R : G.Vertex → G.Vertex → Prop) : Prop :=
  (∀ x y, R x y → G.edge x y) ∧ ∀ x y z, R x z → R y z → x = y

/-- Regular displacement tree, with B children at reached stations and one at reached gates. -/
def Route (R : G.Vertex → G.Vertex → Prop) (B : ℕ) : Prop :=
  G.InTree R ∧ (∀ o, Relation.ReflTransGen R G.root (.inl o) →
    {v | R (.inl o) v}.ncard = B) ∧
    ∀ g, Relation.ReflTransGen R G.root (.inr (.inl g)) →
      {v | R (.inr (.inl g)) v}.ncard = 1

theorem state_injective (k : ℕ) : Function.Injective (G.state k) := by
  intro x y he
  unfold state at he
  split at he <;> simpa [stage, digits] using he

theorem outgoing_injective (o : G.Station) : Function.Injective (G.outgoing o) := by
  intro x y he
  rcases o with ⟨i,h⟩ | ⟨i,h,a,w⟩ | ⟨i,h,t⟩
  · simpa [outgoing, select] using he
  · simp only [outgoing] at he
    have he' := congrFun (G.state_injective _ he) i
    simpa using congrArg (fun z => z.2.1) he'
  · simp only [outgoing, branch] at he
    have ee : Function.update t i x = Function.update t i y := by
      split at he <;> simpa [digits, query] using he
    simpa using congrFun ee i

theorem edge_level {x y : G.Vertex} (h : G.edge x y) : G.level y = G.level x + 1 := by
  rcases x with o | g | z
  · obtain ⟨t, rfl⟩ := h
    rcases o with ⟨i,u⟩ | ⟨i,u,a,w⟩ | ⟨i,u,d⟩
    · rfl
    · simp only [outgoing, state]
      split <;> simp only [stage, digits, level, Fin.val_zero] <;> omega
    · simp only [outgoing, branch]
      split <;> simp only [digits, query, level] <;> omega
  · rcases g with ⟨i,u,a⟩ | ⟨u,t⟩
    · obtain ⟨w, rfl⟩ := h
      rfl
    · obtain ⟨c, _, _, rfl⟩ := h
      rfl
  · exact False.elim h

end SantaClaus.QueryNetwork
