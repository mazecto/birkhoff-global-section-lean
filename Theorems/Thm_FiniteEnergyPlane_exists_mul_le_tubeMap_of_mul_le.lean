import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The weighted lower bound of a plane extends to a thin tube around it. Let `u : ℂ → V 1`
be smooth and nonvanishing with `c₀ ‖z - z'‖ ≤ (1 + ‖z‖ + ‖z'‖) (|Δ aCoord| + ‖Δ proj‖)` for
the values of `u` at all `z, z'`, and suppose that in the coordinates `z = e^{2π(s+it)}` the
functions `aCoord (u) - T s - d`, `proj (u) - x(T t)` and
`e^{-2(Ts+d)} N(e^{2π(s+it)}) ν - M(t) ν` decay like `e^{-bs}` in `C^∞` (`b > 0`), where `N` is
smooth, `(Δ, ν) ↦ Du(z) Δ + N z ν` is injective at every `z`, and `M` is a unitary frame of `ξ`
along `P`. Then the tube map `Φ(z, w) = u z + N z w` satisfies, for some `ρ > 0`, `c > 0` and all
`p, q ∈ ℂ × ball 0 ρ`, `c (‖p.1 - q.1‖ / (1 + ‖p.1‖ + ‖q.1‖) + ‖p.2 - q.2‖) ≤
|aCoord (Φ p) - aCoord (Φ q)| + ‖proj (Φ p) - proj (Φ q)‖`. -/
theorem exists_mul_le_tubeMap_of_mul_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ z, u z ≠ 0) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hslice : ∀ z z' : ℂ, c₀ * ‖z - z'‖ ≤ (1 + ‖z‖ + ‖z'‖) *
      (|aCoord H (u z) - aCoord H (u z')| + ‖proj H (u z) - proj H (u z')‖)) (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiff ℝ ∞ N)
    (hNinj : ∀ (z Δ ν : ℂ), fderiv ℝ u z Δ + N z ν = 0 → Δ = 0 ∧ ν = 0)
    (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hM : IsUnitaryXiFrame J P M)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b) :
    ∃ ρ > 0, ∃ c > 0, ∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ, ∀ q ∈ Set.univ ×ˢ ball (0 : ℂ) ρ,
      c * (‖p.1 - q.1‖ / (1 + ‖p.1‖ + ‖q.1‖) + ‖p.2 - q.2‖) ≤
        |aCoord H (u p.1 + N p.1 p.2) - aCoord H (u q.1 + N q.1 q.2)| +
          ‖proj H (u p.1 + N p.1 p.2) - proj H (u q.1 + N q.1 q.2)‖ := by
  sorry

end FiniteEnergyPlane
