import BalancedFairDivision.Addendum.CakeQueryModel

/-! Output postprocessing for Robertson–Webb protocols preserves their runs up to the output map. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryModel.Protocol

variable {Agent Output Mapped : Type*}

/-- Postprocess a finished output without changing any query decision. -/
def mapOutput (protocol : Protocol Agent Output) (f : Output → Mapped) :
    Protocol Agent Mapped :=
  fun history => Sum.map id f (protocol history)

/-- At every fuel, postprocessing preserves the active history and maps only a halted output. -/
theorem run_mapOutput (protocol : Protocol Agent Output) (f : Output → Mapped)
    (oracle : Oracle Agent) (steps : ℕ) :
    (protocol.mapOutput f).run oracle steps = Sum.map id f (protocol.run oracle steps) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change (protocol.mapOutput f).advance oracle ((protocol.mapOutput f).run oracle steps) =
      Sum.map id f (protocol.advance oracle (protocol.run oracle steps))
    rw [ih]
    cases protocol.run oracle steps with
    | inr output => rfl
    | inl history =>
      change (protocol.mapOutput f).advance oracle (.inl history) =
        Sum.map id f (protocol.advance oracle (.inl history))
      cases h : protocol history <;> simp only [advance, mapOutput, h] <;> rfl

theorem HaltsAt.mapOutput {protocol : Protocol Agent Output} {oracle : Oracle Agent}
    {steps : ℕ} {output : Output} (halted : protocol.HaltsAt oracle steps output)
    (f : Output → Mapped) : (protocol.mapOutput f).HaltsAt oracle steps (f output) := by
  change protocol.run oracle steps = .inr output at halted
  change (protocol.mapOutput f).run oracle steps = .inr (f output)
  rw [run_mapOutput, halted] <;> rfl

end FairDivision.BF.Addendum.CakeQueryModel.Protocol
