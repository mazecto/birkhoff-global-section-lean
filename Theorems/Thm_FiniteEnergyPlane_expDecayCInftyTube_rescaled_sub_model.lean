import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The rescaled tube map converges to its model on the tube. Let `u : ℂ → V 1 \ {0}` with
`aCoord (u) - T s - d` and `proj (u) - x(T t)` decaying like `e^{-bs}` in `C^∞` in the coordinates
`z = e^{2π(s+it)}`, and let `N z : ℂ →L[ℝ] V 1` and a loop `M` with
`e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t)(cToVec ν)` decaying like `e^{-bs}` in `C^∞` for every `ν`.
Then for every `ρ > 0`, `e^{-2(Ts+d)} (u(z) + N(z) w) - (x(T t) + M(t)(cToVec w))` decays like
`e^{-bs}` in `C^∞` on the tube, uniformly in `t` and `w ∈ ball 0 ρ`. -/
theorem expDecayCInftyTube_rescaled_sub_model (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (u : ℂ → V 1) (hu0 : ∀ z, u z ≠ 0)
    (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ =>
      Real.exp (-(2 * (P.T * q.1 + d))) •
          (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2) -
        (P.x (P.T * q.2.1) + M q.2.1 (cToVec q.2.2))) ρ b := by
  sorry

end FiniteEnergyPlane
