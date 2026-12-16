import SantaClaus.Hardness.Effective
import SantaClaus.Hardness.PromiseReduction

/-! The hard side of the parameterized promise problem. -/
namespace SantaClaus

theorem promiseHard :
    WHard promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo := by
  obtain ⟨B⟩ := Trial.builder
  exact Trial.promise_hard B

end SantaClaus
