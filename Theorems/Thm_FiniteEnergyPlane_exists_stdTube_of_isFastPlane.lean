import Definitions.Def_FiniteEnergyPlane_Tube

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A standard tube around a fast plane. Let `u` be a fast finite-energy plane with a
nondegenerate end at `P`. Then there are `ρ, b > 0`, a smooth map `Φ : ℂ × ℂ → V 1` with
`Φ(z, 0) = u z`, and a standard tube structure `(Jbar, Jinf, Sinf)` of width `ρ` and rate `b`
such that on `ℂ × ball 0 ρ` the map `Φ` avoids `0`, has injective derivative and satisfies
`DΦ ∘ Jbar = J̃(Φ) ∘ DΦ`. Moreover `DΦ(0, 0)(τ, 1) = u 0` for some `τ`; in cylindrical
coordinates `aCoord (Φ) - T s - d - α(t, w)` and `proj (Φ) - X(t, w)` decay exponentially in
`C^∞`, uniformly in `w`, for `1`-periodic smooth `α`, `X` with `α(t, 0) = 0` and
`X(t, 0) = x(T t + c)`; every eigenvalue of the loop operator of `Sinf` is an eigenvalue of the
asymptotic operator of `P`; and an eigenvalue of winding `k` for `Sinf` has winding `k + 1`
for `P`. -/
theorem exists_stdTube_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1) :
    ∃ ρ > 0, ∃ b > 0, ∃ (Φ : ℂ × ℂ → V 1) (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Sinf : ℝ → CauchyRiemannIndex.Mat 1),
      IsStdTubeStructure ρ b Jbar Jinf Sinf ∧ ContDiff ℝ ∞ Φ ∧ (∀ z, Φ (z, 0) = u z) ∧
      (∀ p ∈ Set.univ ×ˢ ball (0 : ℂ) ρ, Φ p ≠ 0 ∧ Function.Injective (fderiv ℝ Φ p) ∧
        (fderiv ℝ Φ p).comp (Jbar p) = (Jtilde H J (Φ p)).comp (fderiv ℝ Φ p)) ∧
      (∃ τ : ℂ, fderiv ℝ Φ (0, 0) (τ, 1) = u 0) ∧
      (∃ (d c : ℝ) (α : ℝ × ℂ → ℝ) (X : ℝ × ℂ → V 1),
        ContDiffOn ℝ ∞ α (Set.univ ×ˢ ball (0 : ℂ) ρ) ∧
        ContDiffOn ℝ ∞ X (Set.univ ×ˢ ball (0 : ℂ) ρ) ∧
        (∀ (t : ℝ) (w : ℂ), α (t + 1, w) = α (t, w) ∧ X (t + 1, w) = X (t, w)) ∧
        (∀ t : ℝ, α (t, 0) = 0 ∧ X (t, 0) = P.x (P.T * t + c)) ∧
        ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ =>
          aCoord H (Φ (cylInf q.1 q.2.1, q.2.2)) - P.T * q.1 - d - α (q.2.1, q.2.2)) ρ b ∧
        ExpDecayCInftyTube (fun q : ℝ × ℝ × ℂ =>
          proj H (Φ (cylInf q.1 q.2.1, q.2.2)) - X (q.2.1, q.2.2)) ρ b) ∧
      (∀ (μ : ℝ) e, IsLoopEigen Sinf μ e → ∃ v, IsAsymptoticEigen J P μ v) ∧
      (∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → HasEigenWind J P μ (k + 1)) := by
  sorry

end FiniteEnergyPlane
