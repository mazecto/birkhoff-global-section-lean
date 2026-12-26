import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A separable Banach space of perturbations of a compatible structure `J₀` on `ξ` over `S`. There is a
separable Banach space `Λ` and a family `p ↦ J p` with `δ > 0` such that:
* `J p` is a smooth `dλ₀`-compatible complex structure on `ξ` for `‖p‖ < δ`;
* `J p → J₀` in every `C^k(S)` as `p → 0`;
* `(p, y) ↦ J p y` is `C^∞` on `Λ × V 1`;
* at every `p` with `‖p‖ < δ`, the derivatives `q ↦ ∂_q J p` are dense, uniformly on `S` and
  restricted to `ξ`, among the smooth fields `A` that are tangent to the compatible structures at
  `J p`: `A x` preserves `ξ_x`, anticommutes with `J p x` on `ξ_x`, and satisfies
  `ω₀(A v, J w) + ω₀(J v, A w) = 0` on `ξ_x`. -/
theorem exists_xiStructure_parameter_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
        (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
            omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
          ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖ := by
  sorry

end FiniteEnergyPlane
