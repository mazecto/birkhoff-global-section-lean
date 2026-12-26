import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff ComplexConjugate

/-- Let `c ≠ 0`, `k ∈ ℤ`, `a ∈ ℂ`, and let `w` be `C¹` on the closed unit disk `D̄` with
`w(e^{2πit}) ∈ ℝ c e^{2πikt}`. With `Dw` the derivative within `D̄`, the function
`u(z) = Dw(z)(a - ā z²) - k (a z̄ - ā z) w(z)` satisfies the same boundary condition. -/
theorem fderivWithin_mobius_sub_mem (c : ℂ) (hc : c ≠ 0) (k : ℤ) (a : ℂ) (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ 1 w (closedBall 0 1))
    (hbc : ∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) :
    ∀ t : ℝ, ∃ s : ℝ,
      fderivWithin ℝ w (closedBall 0 1) (ccwLoop 1 t) (a - conj a * ccwLoop 1 t ^ 2) -
        (k : ℂ) * (a * conj (ccwLoop 1 t) - conj a * ccwLoop 1 t) * w (ccwLoop 1 t) =
        s • (c * ccwLoop 1 t ^ k) := by
  sorry

end FiniteEnergyPlane
