import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: a local Fredholm chart at one punctured disk,
regular at the base point, capturing the disks that are close in `C¹` with exponential control on the ends.
Setting, family `p ↦ J p` and base disk `(p₀, Γ₀, u₀)` as in `exists_fredholm_chart_loopClose_puncturedDisk`. Then
there are a separable Banach space `E`, a Banach space `Z`, an open set `U ⊆ Λ × E`, a map
`F : Λ × E → Z` of class `C¹` on `U` and a point `(p₀, x₀) ∈ U` with `F (p₀, x₀) = 0` such that
* the derivative of `F` at `(p₀, x₀)` is onto and its partial derivative in `x` is Fredholm of negative
  index;
* for every `α > 0` there is `r₀ > 0` such that for every `0 < r ≤ r₀` and every neighbourhood `W` of
  `(p₀, x₀)` there is `ε > 0` such that every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`,
  `‖p - p₀‖ < ε` and `IsExpC1Close H r α ε Γ u Γ₀ u₀`, whose boundary loop in the parameter
  disk is uniformly `ε`-close to that of `u₀`, yields a zero `(p, x) ∈ W` of `F`. -/
theorem exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (E Z : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z) (x₀ : E),
      IsOpen U ∧ (p₀, x₀) ∈ U ∧ ContDiffOn ℝ 1 F U ∧ F (p₀, x₀) = 0 ∧
      (fderiv ℝ F (p₀, x₀)).range = ⊤ ∧
      ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0 ∧
      ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ W ∈ 𝓝 (p₀, x₀),
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
          ∃ x : E, (p, x) ∈ W ∧ F (p, x) = 0 := by
  sorry

end FiniteEnergyPlane
