import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Transport of the area form along a flow in the plane. Let `ψ` be a jointly smooth flow of a smooth
autonomous vector field `X` on `ℂ = ℝ²`. For a point `y` and a vector `w`, the area
`ω(X(ψ_s y), Dψ_s(y) w)`, with `ω(a, b) = a.re b.im - a.im b.re`, is differentiable in `s`, and its
derivative is the divergence `div X = (DX · 1).re + (DX · i).im` at `ψ_s y` times the area itself. -/
theorem hasDerivAt_wedge_flow (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (ψ : ℝ → ℂ → ℂ)
    (hψ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ψ p.1 p.2))
    (hflow : ∀ t y, HasDerivAt (fun s => ψ s y) (X (ψ t y)) t) (t : ℝ) (y w : ℂ) :
    HasDerivAt (fun s => (X (ψ s y)).re * (fderiv ℝ (ψ s) y w).im -
        (X (ψ s y)).im * (fderiv ℝ (ψ s) y w).re)
      (((fderiv ℝ X (ψ t y) 1).re + (fderiv ℝ X (ψ t y) Complex.I).im) *
        ((X (ψ t y)).re * (fderiv ℝ (ψ t) y w).im - (X (ψ t y)).im * (fderiv ℝ (ψ t) y w).re)) t := by
  sorry

end FiniteEnergyPlane
