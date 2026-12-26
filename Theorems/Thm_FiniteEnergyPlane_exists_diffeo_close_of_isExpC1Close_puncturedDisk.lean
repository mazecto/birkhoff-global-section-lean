import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrization of punctured disks close to a given one. Let `(p₀, Γ₀, u₀)` be an embedded punctured
`J̃`-holomorphic disk with negative nondegenerate ends and `w = cylWeight Γ₀`. There is `r₁ < 1`, for every
`α > 0` there are `r₀ > 0` and `β > 0`, and for `0 < r ≤ r₀` and `κ > 0` an `ε > 0`, such that for every disk
`(p, Γ, u)` with `IsExpC1Close H r α ε Γ u Γ₀ u₀` some diffeomorphism `ψ` of the plane takes `Γ₀` to `Γ`, is the
identity on `r₁ ≤ |z|`, is `κ`-close to the identity in `C³`, and on the open unit disk minus `Γ₀` satisfies
`‖u ∘ ψ - u₀‖ ≤ κ w ^ β ‖u₀‖` and `w ‖D(u ∘ ψ) - Du₀‖ ≤ κ w ^ β ‖u₀‖`. -/
theorem exists_diffeo_close_of_isExpC1Close_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₁ < (1 : ℝ), ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.Bijective ψ ∧ ψ '' (Γ₀ : Set ℂ) = Γ ∧
          (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) ∧
          (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ) ∧
          ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
            ‖u (ψ z) - u₀ z‖ ≤ κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
            cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤
              κ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ := by
  sorry

end FiniteEnergyPlane
