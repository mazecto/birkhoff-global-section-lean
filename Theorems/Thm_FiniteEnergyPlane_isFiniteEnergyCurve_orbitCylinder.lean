import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- The trivial cylinder `ℝ × x(ℝ)` over a periodic Reeb orbit `P = (x, T)` in logarithmic coordinates: the map
`ζ ↦ e^{2 Re ζ} x(Im ζ)` (the point of `ℝ × S` with `a = Re ζ` over `x(Im ζ)`) is, on every ball, a finite-energy
`J̃`-holomorphic curve; its derivative is injective at every point; and its projection to `S` is
`ζ ↦ x(Im ζ)`. -/
theorem isFiniteEnergyCurve_orbitCylinder (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (w₀ : ℂ) (r : ℝ) :
    IsFiniteEnergyCurve H J (ball w₀ r) (fun ζ : ℂ => Real.exp (2 * ζ.re) • P.x ζ.im) ∧
      (∀ ζ : ℂ, Function.Injective (fderiv ℝ (fun ζ : ℂ => Real.exp (2 * ζ.re) • P.x ζ.im) ζ)) ∧
      ∀ ζ : ℂ, proj H (Real.exp (2 * ζ.re) • P.x ζ.im) = P.x ζ.im := by
  sorry

end FiniteEnergyPlane
