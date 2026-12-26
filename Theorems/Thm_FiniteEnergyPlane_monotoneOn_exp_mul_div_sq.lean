import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace FiniteEnergyPlane

open Set

/-- Let `I` be differentiable on `(0, S)` with `2 (1 - C s) I(s) ≤ s I'(s)` there. Then
`s ↦ e^{2 C s} I(s) / s²` is nondecreasing on `(0, S)`. -/
theorem monotoneOn_exp_mul_div_sq {I I' : ℝ → ℝ} {C S : ℝ}
    (hI : ∀ s ∈ Ioo 0 S, HasDerivAt I (I' s) s)
    (hineq : ∀ s ∈ Ioo 0 S, 2 * (1 - C * s) * I s ≤ s * I' s) :
    MonotoneOn (fun s => Real.exp (2 * C * s) * I s / s ^ 2) (Ioo 0 S) := by
  sorry

end FiniteEnergyPlane
