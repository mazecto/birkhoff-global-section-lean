import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: a local Fredholm chart around one punctured
disk. Setting and family `p ↦ J p` as in `exists_fredholm_cover_puncturedDisk_of_family`. Fix `p₀` with
`‖p₀‖ < δ` and an embedded punctured `J̃ p₀`-holomorphic disk `u₀` with boundary on `e`, winding once around
`e z₀`, with `∫ u₀*dλ > 0` and a nonempty set `Γ₀` of punctures, all negative and asymptotic to orbits of
period at most `C`. Then there are a separable Banach space `E`, a Banach space `Z`, an open set
`U ⊆ Λ × E` and a `C¹` map `F : Λ × E → Z` such that:
* at every zero `(p, x) ∈ U` of `F`, the derivative of `F` is onto and its partial derivative in `x` is
  Fredholm of negative index;
* for some `ε > 0` and every `0 < η ≤ ε`, every disk `u` of the same kind for `J̃ p`, with `‖p‖ < δ`,
  that is `η`-close to `(p₀, Γ₀, u₀)` yields a zero `(p, x) ∈ U` of `F`. Here, writing
  `φ y = (aCoord H y, proj H y) ∈ ℝ × V 1`, `η`-close means: `‖p - p₀‖ < η`; some bijection `σ : Γ ≃ Γ₀`
  moves each puncture by less than `η` and, at each `z ∈ Γ`,
  `dist (φ (u (cylEndAt z s t))) (φ (u₀ (cylEndAt (σ z) s t))) < η` whenever `e^{-2πs} < 2η`; and
  `dist (φ (u z)) (φ (u₀ z)) < η` at every point `z` of the closed unit disk at distance at least `η`
  from `Γ ∪ Γ₀`; and the boundary loops are uniformly `η`-close in the parameter plane: the loops `c`, `c₀`
  with `u (e^{2πit}) = e (c t)` and `u₀ (e^{2πit}) = e (c₀ t)` given by `IsDiskCurve` satisfy
  `dist (c t) (c₀ t) < η` for all `t`. -/
theorem exists_fredholm_chart_loopClose_puncturedDisk (H : V 1 → ℝ)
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
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z),
      IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
      (∀ q ∈ U, F q = 0 →
        (fderiv ℝ F q).range = ⊤ ∧
          ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < η →
        (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
          ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
            dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
              (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
        (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
          dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
        ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0 := by
  sorry

end FiniteEnergyPlane
