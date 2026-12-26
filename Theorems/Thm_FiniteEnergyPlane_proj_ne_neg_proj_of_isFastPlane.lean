import Definitions.Def_FiniteEnergyPlane_OpenBook

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be even with strictly star-shaped level, `J (-x) = J x`, and let `P` be a prime periodic Reeb orbit of Conley–Zehnder index at least `3` with `x(t + T/2) = -x(t)`. The projection to the level of an embedded fast finite-energy plane asymptotic to `P` which misses `P` is disjoint from its antipodal image. -/
theorem proj_ne_neg_proj_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (he : ∀ x, H (-x) = H x)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (hJe : ∀ x, J (-x) = J x)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t)
    (u : ℂ → V 1) (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (hmiss : ∀ z, proj H (u z) ∉ Set.range P.x) (z z' : ℂ) : proj H (u z) ≠ -proj H (u z') := by
  sorry

end FiniteEnergyPlane
