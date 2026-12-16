import SantaClaus.Gap.Network
import Algorithms.SC.CodeLinear

/-! Read the coefficients of independent uniform query words directly
from disjoint positions of the seed registers. -/
noncomputable section
namespace SantaClaus.QueryTag

variable {p : CodePair} {P J s : ℕ}
    (hk : p.k ≤ p.r) (hP : P ≤ J*(s+1))

def index (g : Fin P) : Fin J × Fin (s+1) :=
  finProdFinEquiv.symm (Fin.castLE hP g)

def coeff (d : Fin J → Seed p.r s) (j : Fin 4) (g : Fin P) : Symbols p.k :=
  fun i => d (index hP g).1 (Fin.castLE hk i) 1 j (index hP g).2

def tag (d : Fin J → Seed p.r s) : Query p P :=
  (fun g => p.encodeC (coeff hk hP d 0 g), fun g => p.encodeC (coeff hk hP d 1 g))

private theorem tagAdd (a b : Fin J → Seed p.r s) :
    tag hk hP (a+b) = tag hk hP a + tag hk hP b := by
  apply Prod.ext
  · funext g
    exact Subtype.ext (map_add p.encodeLinear (coeff hk hP a 0 g) (coeff hk hP b 0 g))
  · funext g
    exact Subtype.ext (map_add p.encodeLinear (coeff hk hP a 1 g) (coeff hk hP b 1 g))

theorem onto (hp : p.Good) : Function.Surjective (tag hk hP) := by
  rintro ⟨u,v⟩
  choose f hf using fun i => (p.encode_bijective hp).2 (u i)
  choose g hg using fun i => (p.encode_bijective hp).2 (v i)
  let w (i : Fin P) (k : Fin p.k) (j : Fin 4) := if j = 0 then f i k else g i k
  let x (i : Fin P) := Function.extend (Fin.castLE hk) (w i) 0
  let y := Function.extend (index hP) x 0
  let d : Fin J → Seed p.r s := fun i t _ j a => y (i,a) t j
  have hi : Function.Injective (index hP) :=
    finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hP)
  have hc (j : Fin 4) (i : Fin P) (k : Fin p.k) : coeff hk hP d j i k = w i k j := by
    change y (index hP i) (Fin.castLE hk k) j = _
    unfold y
    rw [hi.extend_apply]
    unfold x
    rw [(Fin.castLE_injective hk).extend_apply]
  refine ⟨d, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · have he : coeff hk hP d 0 i = f i := funext fun k => hc 0 i k
    exact (congrArg p.encodeC he).trans (hf i)
  · have he : coeff hk hP d 1 i = g i := funext fun k => hc 1 i k
    exact (congrArg p.encodeC he).trans (hg i)

private theorem transfer (hp : p.Good) (a b : Query p P) :
    {d | tag hk hP d = a}.ncard ≤ {d | tag hk hP d = b}.ncard := by
  obtain ⟨d,hd⟩ := onto hk hP hp (b-a)
  apply Set.ncard_le_ncard_of_injOn (fun z => z + d)
  · intro z hz
    change tag hk hP z = a at hz
    change tag hk hP (z + d) = b
    rw [tagAdd,hz,hd,add_sub_cancel]
  · exact fun _ _ _ _ e => add_right_cancel e

theorem balanced (hp : p.Good) (a b : Query p P) :
    {d | tag hk hP d = a}.ncard = {d | tag hk hP d = b}.ncard := by
  exact le_antisymm (transfer hk hP hp a b) (transfer hk hP hp b a)

end SantaClaus.QueryTag
