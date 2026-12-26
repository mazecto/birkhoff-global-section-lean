import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.InnerProductSpace.Laplacian

namespace FiniteEnergyPlane

open Laplacian
open scoped ContDiff

/-- Let `u` be a smooth `J̃`-holomorphic map from an open set `U ⊆ ℂ` to the symplectization
`ℝ × S = ℝ^{2n+2} \ {0}`, and write `u = (a, w)`. Then `a = aCoord ∘ u` is smooth on `U` and its
Laplacian is the `dλ`-density of `u`: `Δa = ω₀(∂ₛw, ∂ₜw)` on `U`. In particular `a` is subharmonic. -/
theorem laplacian_aCoord_eq_dlambdaDensity {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V n)
    (hu : ContDiffOn ℝ ∞ u U) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) :
    ContDiffOn ℝ ∞ (fun z => aCoord H (u z)) U ∧
      ∀ z ∈ U, Δ (fun z => aCoord H (u z)) z = dlambdaDensity H u z := by
  sorry

end FiniteEnergyPlane
