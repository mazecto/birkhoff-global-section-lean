import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Nondegeneracy of the tube map on a uniform tube. Let `u : ℂ → V 1 \ {0}` be smooth, with
`aCoord (u) - T s - d` and `proj (u) - x(T t)` decaying like `e^{-bs}` in `C^∞` in the
coordinates `z = e^{2π(s+it)}`. Let `N z : ℂ →L[ℝ] V 1` be smooth with
`(Δ, ν) ↦ Du(z) Δ + N z ν` injective for every `z`, and let `M` be a unitary frame of `ξ` along
`P` such that `e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t) ν` decays like `e^{-bs}` in `C^∞`. Then the
map `Φ(z, w) = u z + N z w` is nonzero and has injective derivative on `ℂ × ball 0 ρ` for some
`ρ > 0`. -/
theorem exists_ball_tubeMap_ne_zero_injective (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ z, u z ≠ 0) (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiff ℝ ∞ N)
    (hNinj : ∀ (z Δ ν : ℂ), fderiv ℝ u z Δ + N z ν = 0 → Δ = 0 ∧ ν = 0)
    (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hM : IsUnitaryXiFrame J P M)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b) :
    ∃ ρ > 0, ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ, u p.1 + N p.1 p.2 ≠ 0 ∧
      Function.Injective (fderiv ℝ (fun q : ℂ × ℂ => u q.1 + N q.1 q.2) p) := by
  sorry

end FiniteEnergyPlane
