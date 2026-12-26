import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- A compatible complex structure on `ξ` adapted to a disk on which `dλ` is positive. Let `w`
be a smooth map, injective on the disk of radius `R > 1`, with values in `S` there, such that
`dλ(∂ₛw, ∂ₜw) > 0` on that disk. Then some smooth compatible `J₀` maps `π_ξ ∂ₛw` to
`π_ξ ∂ₜw` at every point of the closed unit disk. -/
theorem exists_isCompatibleXiStructure_piXi_ds_eq (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V 1) (R : ℝ) (hR : 1 < R)
    (hw : ContDiff ℝ ∞ w) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hinj : Set.InjOn w (ball 0 R))
    (hpos : ∀ z ∈ ball (0 : ℂ) R, 0 < omega0 (ds w z) (dt w z)) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, J₀ (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z) := by
  sorry

end FiniteEnergyPlane
