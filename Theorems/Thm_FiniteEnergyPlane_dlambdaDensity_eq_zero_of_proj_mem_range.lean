import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Maps over a periodic orbit carry no `dλ`. Let `P = (x, T)` be a prime periodic Reeb orbit on the strictly
star-shaped level `S`, `U ⊆ ℂ` open, and `u : ℂ → V 1` a map whose projection `proj ∘ u` to `S` takes values in
`x(ℝ)` on `U`. Then the `dλ`-density `ω₀(∂ₛ(proj ∘ u), ∂ₜ(proj ∘ u))` of `u` vanishes at every point of `U`. -/
theorem dlambdaDensity_eq_zero_of_proj_mem_range (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V 1)
    (hu : ∀ z ∈ U, proj H (u z) ∈ Set.range P.x) :
    ∀ z ∈ U, dlambdaDensity H u z = 0 := by
  sorry

end FiniteEnergyPlane
