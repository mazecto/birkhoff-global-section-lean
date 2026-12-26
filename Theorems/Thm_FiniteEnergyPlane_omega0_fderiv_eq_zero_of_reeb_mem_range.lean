import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- If the Reeb vector at `f(z)` is in the image of `Df(z)`, for a map `f` into `S`, then `ω₀` vanishes on that
image. -/
theorem omega0_fderiv_eq_zero_of_reeb_mem_range (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (f : ℂ → V 1) (z : ℂ) (hf : DifferentiableAt ℝ f z) (hS : ∀ᶠ w in 𝓝 z, H (f w) = 1)
    (hR : reeb H (f z) ∈ Set.range (fderiv ℝ f z)) (p q : ℂ) :
    omega0 (fderiv ℝ f z p) (fderiv ℝ f z q) = 0 := by
  sorry

end FiniteEnergyPlane
