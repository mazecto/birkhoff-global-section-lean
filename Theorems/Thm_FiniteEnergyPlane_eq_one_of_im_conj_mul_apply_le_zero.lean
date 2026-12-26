import Mathlib

namespace FiniteEnergyPlane

open Filter Topology ComplexConjugate

/-- Let `L : ℂ → ℂ` be `ℝ`-linear and preserve `ω(z, w) = Im (z̄ w)`. If `u = e^{iα}` satisfies
`L u = c u` with `c > 0`, and `β ↦ ω(e^{iβ}, L e^{iβ})` has constant sign (`≤ 0` throughout, or
`≥ 0` throughout) on a neighbourhood of `α`, then `c = 1`. -/
theorem eq_one_of_im_conj_mul_apply_le_zero {L : ℂ →ₗ[ℝ] ℂ}
    (hL : ∀ z w, (conj (L z) * L w).im = (conj z * w).im) {α c : ℝ} (hc : 0 < c)
    (hu : L (Complex.exp (α * Complex.I)) = c * Complex.exp (α * Complex.I))
    (hsign : (∀ᶠ β : ℝ in 𝓝 α, (conj (Complex.exp ((β : ℂ) * Complex.I)) *
        L (Complex.exp ((β : ℂ) * Complex.I))).im ≤ 0) ∨
      (∀ᶠ β : ℝ in 𝓝 α, 0 ≤ (conj (Complex.exp ((β : ℂ) * Complex.I)) *
        L (Complex.exp ((β : ℂ) * Complex.I))).im)) : c = 1 := by
  sorry

end FiniteEnergyPlane
