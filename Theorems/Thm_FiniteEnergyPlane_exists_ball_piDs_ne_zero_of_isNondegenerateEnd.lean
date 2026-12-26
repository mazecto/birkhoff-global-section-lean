import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Near a nondegenerate puncture `z₀` (Hryniewicz, Definition 2.9, either sign) of a finite-energy
curve on `B(z₀, r) \ {z₀}`, if `π ∂ₛu` has nonzero values arbitrarily close to `z₀`, then it has no
zeros at all on some punctured disc around `z₀`. -/
theorem exists_ball_piDs_ne_zero_of_isNondegenerateEnd (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (ball z₀ r \ {z₀}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z₀) P ε)
    (hfreq : ∀ ρ > (0 : ℝ), ∃ z ∈ ball z₀ ρ \ {z₀}, piDs H u z ≠ 0) :
    ∃ ρ > (0 : ℝ), ∀ z ∈ ball z₀ ρ \ {z₀}, piDs H u z ≠ 0 := by
  sorry

end FiniteEnergyPlane
