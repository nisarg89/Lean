import EF1FPO.StronglyPolynomial.ProducerScale
import EF1FPO.StronglyPolynomial.RowsRAM
import EF1FPO.StronglyPolynomial.ScalarEnvelope

/-! Concrete instantiation of the producer's row stage using the existing native scan. -/

set_option autoImplicit false

namespace EF1FPO.V5ProducerScaleNative

noncomputable abbrev stage : V5ProducerComposition.Stage := V5ProducerScale.stage V5ScalarEnvelope.Q


theorem rows_run : V5ProducerScale.RowsRun V5ScalarEnvelope.Q := by
  intro n m W a b s hs hQ entry hb hnum hden
  exact V5ScalarEnvelope.rows_run
    (fun he hsafe => V5RowsRAM.rows_correct he hsafe) a b s hs hQ entry hb hnum hden

theorem scaleSound (ports : V5ProducerScale.Ports) :
    V5ProducerComposition.ScaleSound (V5ProducerScale.representation ports) stage :=
  V5ProducerScale.scaleSound_of_rowsRun ports V5ScalarEnvelope.Q rows_run

end EF1FPO.V5ProducerScaleNative
