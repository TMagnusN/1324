module

public import Av1324C30aLB.CertSmallCheck
public import Av1324C30aLB.Divergence

@[expose] public section

namespace Av1324C30aLB

/-- The avoidance series diverges throughout the open interval above zActual. -/
theorem main_solution (z₁ : ℝ) (hz₁ : zActual < z₁) :
    ¬ Summable (fun n : ℕ => (avCount n : ℝ) * z₁ ^ n) :=
  divergence cert_smallWL_sound cert_smallRhoMir_sound z₁ hz₁

end Av1324C30aLB
