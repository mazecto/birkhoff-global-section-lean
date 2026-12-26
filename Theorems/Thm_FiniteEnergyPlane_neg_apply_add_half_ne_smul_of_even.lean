import Definitions.Def_FiniteEnergyPlane_Winding

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Let `H` be even with strictly star-shaped level, `J (-x) = J x`, and let `P` be a periodic Reeb orbit with `x(t + T/2) = -x(t)`. If `v` is an eigenvector of the asymptotic operator of `P` with odd winding number in the global frame, then `-v(t + 1/2)` is never a positive multiple of `v(t)`. -/
theorem neg_apply_add_half_ne_smul_of_even (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (he : ∀ x, H (-x) = H x) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (hJe : ∀ x, J (-x) = J x) (P : ReebOrbit H) (hs : ∀ t, P.x (t + P.T / 2) = -P.x t) (μ : ℝ)
    (v : ℝ → V 1) (hv : IsAsymptoticEigen J P μ v) (k : ℤ) (hk : Odd k) (hw : HasXiLoopWind P v k)
    (t c : ℝ) (hc : 0 < c) : -v (t + 1 / 2) ≠ c • v t := by
  sorry

end FiniteEnergyPlane
