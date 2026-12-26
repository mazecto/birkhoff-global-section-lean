import Mathlib

namespace FiniteEnergyPlane

/-- A symmetric real-bilinear map `B : ℂ × ℂ → ℂ` is controlled by one partial map and its
Cauchy–Riemann part: if `‖B v 1 + i B v i‖ ≤ M ‖v‖` for all `v`, then for every `ζ ≠ 0`,
`‖B‖ ≤ 2 (‖B ζ‖ / ‖ζ‖ + M)`. -/
theorem norm_le_of_symm_of_norm_dbar_le (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    (hB : ∀ v u, B v u = B u v) (ζ : ℂ) (hζ : ζ ≠ 0) (M : ℝ)
    (hM : ∀ v, ‖B v 1 + Complex.I * B v Complex.I‖ ≤ M * ‖v‖) :
    ‖B‖ ≤ 2 * (‖B ζ‖ / ‖ζ‖ + M) := by
  sorry

end FiniteEnergyPlane
