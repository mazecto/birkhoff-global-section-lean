import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The rescaled derivative of the tube map converges to the derivative of its model on the tube.
Let `u : ℂ → V 1 \ {0}` be smooth with `aCoord (u) - T s - d` and `proj (u) - x(T t)` decaying like
`e^{-bs}` in `C^∞` in the coordinates `z = e^{2π(s+it)}`, let `N : ℂ → (ℂ →L[ℝ] V 1)` and a loop
`M` be smooth with `e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t)(cToVec ν)` decaying like `e^{-bs}` in `C^∞`
for every `ν`, and put `Φ(z, w) = u(z) + N(z) w`, `Y(ζ, w) = e^{2T Re ζ} (x(T Im ζ) + M(Im ζ)(cToVec w))`.
Then for every `ρ > 0`, `e^{-2(Ts+d)} DΦ(z, w) ∘ cylScale s t - DY(it, w)` decays like `e^{-bs}`
in `C^∞` on the tube, uniformly in `t` and `w ∈ ball 0 ρ`. -/
theorem expDecayCInftyTube_rescaled_fderiv_sub_model (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ z, u z ≠ 0) (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiff ℝ ∞ N) (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1)
    (hM : ContDiff ℝ ∞ M)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ =>
      Real.exp (-(2 * (P.T * q.1 + d))) •
          (fderiv ℝ (fun p : ℂ × ℂ => u p.1 + N p.1 p.2) (cylInf q.1 q.2.1, q.2.2)).comp
            (cylScale q.1 q.2.1) -
        fderiv ℝ (fun p : ℂ × ℂ => Real.exp (2 * P.T * p.1.re) •
          (P.x (P.T * p.1.im) + M p.1.im (cToVec p.2))) ((q.2.1 : ℂ) * Complex.I, q.2.2)) ρ b := by
  sorry

end FiniteEnergyPlane
