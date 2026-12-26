import Definitions.Def_FiniteEnergyPlane_TubeFamily

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Uniform immersion bounds for a tube map in cylindrical coordinates. In the setting of
`exists_cylBounds_tubeMap`, let `Ξ(s, t, w) = (aCoord, proj)(u ζ + N ζ w)` with `ζ = e^{2π(s+it)}`.
Then for some `r, c > 0` and `s₀`, on `(s₀, ∞) × ℝ × ball 0 r` the map `u ζ + N ζ w` is nonzero,
`Ξ` is smooth, every derivative `D^m Ξ` with `m ≥ 1` is bounded for large `s`, and
`c ‖h‖ ≤ ‖DΞ h‖`. -/
theorem exists_cylInf_tubeMap_immersion_bounds (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (P : ReebOrbit H) (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ z, u z ≠ 0) (d b : ℝ) (hb : 0 < b)
    (ha : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u cylInf p - P.T * p.1 - d) b)
    (hw : ExpDecayCInfty (fun p : ℝ × ℝ => endW H u cylInf p - P.x (P.T * p.2)) b)
    (N : ℂ → ℂ →L[ℝ] V 1) (hN : ContDiff ℝ ∞ N)
    (hNinj : ∀ (z Δ ν : ℂ), fderiv ℝ u z Δ + N z ν = 0 → Δ = 0 ∧ ν = 0)
    (M : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] V 1) (hM : IsUnitaryXiFrame J P M)
    (hNM : ∀ ν : ℂ, ExpDecayCInfty (fun p : ℝ × ℝ =>
      Real.exp (-(2 * (P.T * p.1 + d))) • N (cylInf p.1 p.2) ν - M p.2 (cToVec ν)) b) :
    ∃ r > 0, ∃ c > 0, ∃ s₀ : ℝ,
      (∀ q ∈ Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r,
        u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2 ≠ 0) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℂ =>
          (aCoord H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2),
            proj H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2)))
        (Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ C s₁ : ℝ, ∀ q ∈ Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r, s₁ ≤ q.1 →
        ‖iteratedFDeriv ℝ m (fun q : ℝ × ℝ × ℂ =>
          (aCoord H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2),
            proj H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2))) q‖ ≤ C) ∧
      ∀ q ∈ Ioi s₀ ×ˢ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r, ∀ h : ℝ × ℝ × ℂ,
        c * ‖h‖ ≤ ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          (aCoord H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2),
            proj H (u (cylInf q.1 q.2.1) + N (cylInf q.1 q.2.1) q.2.2))) q h‖ := by
  sorry

end FiniteEnergyPlane
