import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerManuscriptAnalyticData
import BalancedEF1fPO.Proofs.Shared.Verification.Sperner.ComputationalKKMGramMesh
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductIntegerTable
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling
/-! The denominator-cleared data and exact Gram separation parameters of the manuscript. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerUniformIntegerPreprocessRAM
open FairDivision.FE
structure Case where
  d : ℕ
  m : ℕ
  values : Fin (d + 1) → Fin m → ℚ
  enoughItems : d + 1 ≤ m

def n (a : Case) : ℕ := a.d + 1

def scaled (a : Case) : Fin (n a) → Fin a.m → ℚ :=
  fixedAgentProductScaledValues a.values

def V (a : Case) : ℕ := rationalTableValueBound (scaled a)

def coefficient (a : Case) : ℕ := 2 * a.m * V a + 1

def D (a : Case) : ℕ := gramGapDenominator (n a + 1) (coefficient a)

def inputWords (a : Case) : List ℕ := n a :: fixedAgentValuationWordTape a.values

/-- The preprocessor emits n,V,D followed by the ordinary grouped scaled
table (whose own first two words are m and n*m). -/
def outputWords (a : Case) : List ℕ :=
  [n a, V a, D a] ++ fixedAgentValuationWordTape (scaled a)

theorem scaled_value_bound (a : Case) :
    ∀ i g, |scaled a i g| ≤ (V a : ℚ) := by
  intro i g
  have h := rationalTableNum_abs_le_bound (scaled a) i g
  change |rationalTableNum (fixedAgentProductScaledValues a.values) i g| ≤ (V a : ℤ) at h
  rw [fixedAgentProductScaledValues_num_eq] at h
  have val : scaled a i g = (fixedAgentProductIntegerValues a.values i g : ℚ) := fixedAgentProductScaledValues_eq_integer a.values i g
  rw [val]
  exact_mod_cast h

/-- The actual integerized instance consumed by the finite-parameter
coloring and label machine. -/
def «instance» (a : Case) : SpernerActualManuscriptColoring.Instance where
  d := a.d
  m := a.m
  v := scaled a
  V := V a
  D := D a
  enoughItems := a.enoughItems
  V_nonneg := Nat.cast_nonneg _
  value_bound := scaled_value_bound a
  D_pos := gramGapDenominator_pos _ _

end FairDivision.FE.SpernerUniformIntegerPreprocessRAM
