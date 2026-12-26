import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Normal coordinates in a tube around a plane are controlled by distances to the orbit. Let
`P` be a prime periodic Reeb orbit, `M` a unitary frame of `ξ` along `P`, and let
`u : ℂ → V 1 \ {0}` and `N z : ℂ →L[ℝ] V 1` be such that, in the coordinates
`z = e^{2π(s+it)}`, `aCoord (u) - T s - d`, `proj (u) - x(T t)` and
`e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t) ν` decay like `e^{-bs}` in `C^∞`. Then there are
`r₀ > 0`, `C` and `R` such that for `|ζ| ≥ R` and `|w| ≤ r₀` the point `u ζ + N ζ w` is nonzero
and `|w| ≤ C (dist(proj (u ζ + N ζ w), P) + dist(proj (u ζ), P))`. -/
theorem exists_norm_le_infDist_tubeMap (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (u : ℂ → V 1) (hu0 : ∀ z, u z ≠ 0) (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1)
    (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hM : IsUnitaryXiFrame J P M)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b) :
    ∃ r₀ > 0, ∃ C R : ℝ, ∀ ζ w : ℂ, R ≤ ‖ζ‖ → ‖w‖ ≤ r₀ →
      u ζ + N ζ w ≠ 0 ∧
      ‖w‖ ≤ C * (infDist (proj H (u ζ + N ζ w)) (Set.range P.x) +
        infDist (proj H (u ζ)) (Set.range P.x)) := by
  sorry

end FiniteEnergyPlane
