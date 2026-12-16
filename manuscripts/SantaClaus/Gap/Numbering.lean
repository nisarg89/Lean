import SantaClaus.Gap.NetworkTargets

/-! Concrete indices for the two query tables. Product indices are row-major.
Function indices read coordinate zero as the least significant digit. -/
noncomputable section
namespace SantaClaus.QueryNetwork

namespace Index
variable {α β : Type} {m n : ℕ}

def sum (a : α ≃ Fin m) (b : β ≃ Fin n) : α ⊕ β ≃ Fin (m+n) :=
  (Equiv.sumCongr a b).trans finSumFinEquiv

def pair (a : α ≃ Fin m) (b : β ≃ Fin n) : α × β ≃ Fin (m*n) :=
  (Equiv.prodCongr a b).trans finProdFinEquiv

def func (a : α ≃ Fin m) (b : β ≃ Fin n) : (α → β) ≃ Fin (n^m) :=
  (Equiv.arrowCongr a b).trans finFunctionFinEquiv

def blocks {u : Fin m → Type} {sizes : Fin m → ℕ} (b : ∀ i, u i ≃ Fin (sizes i)) :
    (Σ i, u i) ≃ Fin (∑ i, sizes i) :=
  (Equiv.sigmaCongrRight b).trans finSigmaFinEquiv

theorem pair_rank (a : α ≃ Fin m) (b : β ≃ Fin n) (x : α) (y : β) :
    (pair a b (x,y)).val = (b y).val + n*(a x).val := rfl

theorem func_rank (a : α ≃ Fin m) (b : β ≃ Fin n) (x : α → β) :
    (func a b x).val = ∑ i : Fin m, (b (x (a.symm i))).val * n^i.val := finFunctionFinEquiv_apply (fun i => b (x (a.symm i)))

theorem block_rank {u : Fin m → Type} {sizes : Fin m → ℕ}
    (b : ∀ i, u i ≃ Fin (sizes i)) (i : Fin m) (x : u i) :
    (blocks b ⟨i,x⟩).val =
      (∑ j : Fin i.val, sizes (Fin.castLE i.isLt.le j)) + (b i x).val := finSigmaFinEquiv_apply (n := sizes) ⟨i, b i x⟩

end Index

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)
variable (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383)

def claimNumbers (_ : QueryNetwork p J s P) (e : CodeField ≃ Fin 16384) :
    (Fin J → Symbols p.r) ≃ Fin (16384 ^ (p.r * J)) :=
  (Index.func (Equiv.refl (Fin J)) (Index.func (Equiv.refl (Fin p.r)) e)).trans
    (finCongr (pow_mul 16384 p.r J).symm)

-- uses: tokenCount
theorem tokenDigits :
    (((16384^(s+1))^4)^16383)^p.r = G.D := by
  rw [G.tokenCount, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  ring

def tokenNumbers (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) :
    G.Token ≃ Fin G.D :=
  (Index.func (Equiv.refl (Fin p.r)) (Index.func u (Index.func (Equiv.refl (Fin 4))
    (Index.func (Equiv.refl (Fin (s+1))) e)))).trans (finCongr G.tokenDigits)

def hsize := (G.D*(G.D*G.D))^J
def dsize := G.D^J

def osize := J*G.hsize + ((∑ i, G.hsize*(G.D*G.count i)) + J*(G.hsize*G.dsize))
def gsize := J*(G.hsize*G.D) + G.hsize*G.dsize
def vsize := G.osize + (G.gsize + G.dsize*(G.dsize*G.dsize))

def historyNumbers (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) :
    G.History ≃ Fin G.hsize :=
  let z := G.tokenNumbers e u
  Index.func (Equiv.refl (Fin J)) (Index.pair z (Index.pair z z))

def digitNumbers (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) :
    G.Digits ≃ Fin G.dsize :=
  Index.func (Equiv.refl (Fin J)) (G.tokenNumbers e u)

def stationNumbers (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) :
    G.Station ≃ Fin G.osize :=
  let h := G.historyNumbers e u
  let z := G.tokenNumbers e u
  let index := Equiv.refl (Fin J)
  Index.sum (Index.pair index h)
    (Index.sum (Index.blocks (fun i => Index.pair h (Index.pair z (Equiv.refl (Fin (G.count i))))))
      (Index.pair index (Index.pair h (G.digitNumbers e u))))

def gateNumbers (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) :
    G.Gate ≃ Fin G.gsize :=
  let h := G.historyNumbers e u
  Index.sum (Index.pair (Equiv.refl (Fin J)) (Index.pair h (G.tokenNumbers e u)))
    (Index.pair h (G.digitNumbers e u))

def vertexNumbers (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) :
    G.Vertex ≃ Fin G.vsize :=
  let d := G.digitNumbers e u
  Index.sum (G.stationNumbers e u)
    (Index.sum (G.gateNumbers e u) (Index.pair d (Index.pair d d)))

variable [NeZero J]

def numbering (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) : G.Numbering where
  O := G.osize
  N := G.gsize
  M := G.vsize - 1
  ord := G.stationNumbers e u
  gate := G.gateNumbers e u
  good := (G.vertexNumbers e u).trans (finCongr (Nat.sub_add_cancel
    (Nat.zero_lt_of_lt ((G.vertexNumbers e u) G.root).isLt)).symm)
  seed := G.tokenNumbers e u

-- uses: numberedTarget_exact
def indexTargets (e : CodeField ≃ Fin 16384) (u : CodeFieldˣ ≃ Fin 16383) (hd : 1 < G.D) :
    IncidenceList.Targets (G.table (G.numbering e u) hd) :=
  G.targets (G.claimNumbers e) (G.numbering e u) hd

end SantaClaus.QueryNetwork
