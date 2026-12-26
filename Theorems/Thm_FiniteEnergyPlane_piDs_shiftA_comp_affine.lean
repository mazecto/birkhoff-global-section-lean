import Definitions.Def_FiniteEnergyPlane_Fredholm

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The `ξ`-component `π ∂ₛ` (`piDs`, global frame) of a translated and affinely reparametrized map:
if `u` avoids `0` near `a + δ w` and `proj ∘ u` is differentiable at `a + δ w`, then for every
`c ∈ ℝ` the map `w ↦ (c · u)(a + δ w)` satisfies `π ∂ₛ(c · u)(a + δ ·)(w) = δ · π ∂ₛu(a + δ w)`. -/
theorem piDs_shiftA_comp_affine (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) := by
  sorry

end FiniteEnergyPlane
