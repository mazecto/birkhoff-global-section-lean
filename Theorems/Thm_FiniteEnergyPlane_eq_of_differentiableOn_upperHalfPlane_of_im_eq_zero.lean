import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace FiniteEnergyPlane

/-- A bounded holomorphic function on the open upper half-plane that extends continuously to the
closed upper half-plane with real values on the real axis is constant. Let `h` be complex
differentiable on `{0 < Im z}`, continuous on `{0 ≤ Im z}`, bounded by `C` on `{0 < Im z}`, and
real on `ℝ`. Then `h` is constant on the closed upper half-plane. -/
theorem eq_of_differentiableOn_upperHalfPlane_of_im_eq_zero (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {z | 0 < z.im}) (hc : ContinuousOn h {z | 0 ≤ z.im}) (C : ℝ)
    (hb : ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ C) (hreal : ∀ x : ℝ, (h x).im = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → 0 ≤ z₂.im → h z₁ = h z₂ := by
  sorry

end FiniteEnergyPlane
