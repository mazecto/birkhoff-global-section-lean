import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A finite-energy `J̃`-holomorphic curve on the punctured disc `B(z₀, r) \ {z₀}`, read in the
coordinate `z ↦ z₀ + r z`, is a finite-energy `J̃`-holomorphic curve on the punctured unit disc,
and the derivative of its projection to `S` is `r` times that of `u` at `z₀ + r z`. -/
theorem isFiniteEnergyCurve_comp_affine {n : ℕ} (H : V n → ℝ) (J : V n → V n →L[ℝ] V n)
    (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball z₀ r \ {z₀}) u) :
    IsFiniteEnergyCurve H J (ball 0 1 \ {0}) (fun z => u (z₀ + (r : ℂ) * z)) ∧
      ∀ z : ℂ, fderiv ℝ (fun z => proj H (u (z₀ + (r : ℂ) * z))) z =
        r • fderiv ℝ (fun z => proj H (u z)) (z₀ + (r : ℂ) * z) := by
  sorry

end FiniteEnergyPlane
