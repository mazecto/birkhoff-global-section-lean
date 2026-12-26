import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `U : ℝ × ℂ → V 1` be a nowhere vanishing `C¹` family whose `pageMap H U` has injective
derivative and is positive against the Reeb field, and let `K` be a compact subset of the image of
`pageMap H U`. There is `ε > 0` such that, whenever a Reeb trajectory `y` is in `K` at time `t`, for
`s` near `t` the point `y s` lies on the leaf `pageMap H U (f s, ·)` for a real function `f` whose
derivative at `t` is at least `ε`. -/
theorem exists_pos_le_leaf_speed (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (U : ℝ × ℂ → V 1) (hU : ContDiff ℝ 1 U) (hne : ∀ p, U p ≠ 0)
    (hinj : ∀ p, Function.Injective (fderiv ℝ (pageMap H U) p))
    (hpos : ∀ p, IsReebPositiveAt H U p)
    (K : Set (V 1)) (hK : IsCompact K) (hKU : K ⊆ Set.range (pageMap H U)) :
    ∃ ε > 0, ∀ y : ℝ → V 1, IsReebTrajectory H y → ∀ t, y t ∈ K →
      ∃ (f : ℝ → ℝ) (d : ℝ), ε ≤ d ∧ HasDerivAt f d t ∧
        ∀ᶠ s in 𝓝 t, y s ∈ Set.range (fun z => pageMap H U (f s, z)) := by
  sorry

end FiniteEnergyPlane
