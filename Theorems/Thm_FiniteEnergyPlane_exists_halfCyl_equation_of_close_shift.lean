import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `w` be a smooth map from a half-cylinder `s > s₀` to a strictly star-shaped level
`S ⊆ ℝ⁴` with `π ∂ₛw + J(w) π ∂ₜw = 0`, such that for every `m` and `ε > 0` and all large `s` the
slice `w(s, ·)` is `ε`-close, with all derivatives of order `≤ m`, to a phase shift `x(T · + c)` of a
periodic Reeb orbit `P = (x, T)` (`c` may depend on `s`). Then in suitable coordinates of `ξ`, after a
shift of `s`, the map `π ∂ₛw` becomes a solution `ζ` of a linear equation
`∂ₛζ + J₀ ∂ₜζ + S ζ = 0` that tends to `0` uniformly. The slices of `S` are uniformly close to phase
shifts of a symmetric loop `S∞`, the first two `s`-derivatives of `S` tend to `0`, and the
eigenvalues of `-J₀ ∂ₜ - S∞` with their windings are those of the asymptotic operator `A_P`. The
coordinates preserve zeros and winding numbers of slices and distort lengths by a bounded factor. -/
theorem exists_halfCyl_equation_of_close_shift (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (P : ReebOrbit H)
    (w : ℝ × ℝ → V 1) (s₀ : ℝ) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, w (s, t + 1) = w (s, t))
    (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ, piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0)) +
      J (w (s, t)) (piXi H (w (s, t)) (fderiv ℝ w (s, t) (0, 1))) = 0)
    (hclose : ∀ m : ℕ, ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ j ≤ m, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => w p - P.x (P.T * p.2 + c)) (s, t)‖ ≤ ε) :
    ∃ Sinf : ℝ → CauchyRiemannIndex.Mat 1, CauchyRiemannIndex.IsSymLoop Sinf ∧
      (∀ i j, ContDiff ℝ ∞ (fun t => Sinf t i j)) ∧
      (∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k ↔ HasEigenWind J P μ k) ∧
      ∃ (S : ℝ × ℝ → CauchyRiemannIndex.Mat 1) (ζ : ℝ × ℝ → CauchyRiemannIndex.Vec 1) (σ C : ℝ),
        s₀ < σ ∧ (∀ i j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => S p i j)) ∧
        (∀ s t : ℝ, S (s, t + 1) = S (s, t)) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ∀ i j,
          |S (s, t) i j - Sinf (t + c) i j| ≤ η) ∧
        (∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ, ∀ i j,
          |iteratedFDeriv ℝ 1 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η ∧
          |iteratedFDeriv ℝ 2 (fun p => S p i j) (s, t) (fun _ => (1, 0))| ≤ η) ∧
        IsHalfCylSolution S ζ ∧ TendstoZeroUnif ζ ∧
        ∀ s > 0,
          (∀ t : ℝ, ‖piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0))‖ ≤ C * ‖ζ (s, t)‖) ∧
          (∀ t : ℝ, piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)) = 0 → ζ (s, t) = 0) ∧
          ((∀ t : ℝ, ζ (s, t) ≠ 0) → ∀ k : ℤ,
            (HasLoopWind (fun t => xiCoordC H (w (s + σ, t))
              (piXi H (w (s + σ, t)) (fderiv ℝ w (s + σ, t) (1, 0)))) k ↔
              HasLoopWind (fun t => vecToC (ζ (s, t))) k)) := by
  sorry

end FiniteEnergyPlane
