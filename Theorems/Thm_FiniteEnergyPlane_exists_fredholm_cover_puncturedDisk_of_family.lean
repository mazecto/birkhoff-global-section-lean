import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FredholmBanach_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11. Setting of
`exists_xiClose_forall_not_puncturedDisk`, for an arbitrary family `p ↦ J p` over a separable Banach
space `Λ` such that `J p` is compatible for `‖p‖ < δ`, `(p, y) ↦ J p y` is `C^∞`, and at every
`‖p‖ < δ` the derivatives `q ↦ ∂_q J p` are dense, uniformly on `S` and restricted to `ξ`, among the
smooth fields tangent to the compatible structures at `J p`. Then there are countably many `C¹` maps
`F i : Λ × E i → Z i` on open sets `U i` (`E i` separable Banach, `Z i` Banach) such that:
* at every zero `(p, x) ∈ U i` of `F i`, the derivative of `F i` is onto and its partial derivative in
  `x` is Fredholm of negative index;
* for `‖p‖ < δ`, every embedded punctured `J̃ p`-holomorphic disk with boundary on `e`, winding once
  around `e z₀`, with `∫ u*dλ > 0` and a nonempty set of punctures, all negative and asymptotic to
  orbits of period at most `C`, yields a zero `(p, x) ∈ U i` of some `F i`. -/
theorem exists_fredholm_cover_puncturedDisk_of_family (H : V 1 → ℝ)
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
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖) :
    ∃ (E Z : ℕ → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
      (_ : ∀ i, CompleteSpace (E i)) (_ : ∀ i, TopologicalSpace.SeparableSpace (E i))
      (_ : ∀ i, NormedAddCommGroup (Z i)) (_ : ∀ i, NormedSpace ℝ (Z i))
      (_ : ∀ i, CompleteSpace (Z i))
      (U : ∀ i, Set (Λ × E i)) (F : ∀ i, Λ × E i → Z i),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (F i) (U i)) ∧
      (∀ i, ∀ q ∈ U i, F i q = 0 →
        (fderiv ℝ (F i) q).range = ⊤ ∧
          ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i))).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ (F i) q).comp (ContinuousLinearMap.inr ℝ Λ (E i)))
            < 0) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1), Γ.Nonempty →
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ∃ i, ∃ x : E i, (p, x) ∈ U i ∧ F i (p, x) = 0 := by
  sorry

end FiniteEnergyPlane
