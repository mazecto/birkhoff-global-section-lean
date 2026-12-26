import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Uniform weighted bounds for derivatives up to order three. Let `(p₀, Γ₀, u₀)` be a punctured
`J̃`-holomorphic disk with negative nondegenerate ends, with boundary on an embedded disk `e(B_ρ)` with one nicely
elliptic point, and `w = cylWeight Γ₀`. There are `κ₀ > 0` and `K` such that for every disk `(p, Γ, u)`
with `‖p - p₀‖ < κ₀` and every diffeomorphism `ψ` of the plane, `κ₀`-close to the identity in `C³`, the identity on
`r₁ ≤ |z|`, with `ψ(Γ₀) = Γ`: if `‖u ∘ ψ - u₀‖` and `w ‖D(u ∘ ψ) - Du₀‖` are at most `κ₀ ‖u₀‖` on the punctured open disk
and the boundary loops in the parameter disk are `κ₀`-close, then `w ^ k ‖D^k(u ∘ ψ)‖ ≤ K ‖u₀‖` there for `k ≤ 3`. -/
theorem exists_weighted_third_deriv_bound_of_close_puncturedDisk (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (r₁ : ℝ) (hr₁ : r₁ < 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ K : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ₀ →
      ∀ (Γ : Finset ℂ) (u : ℂ → V 1) (ψ : ℂ → ℂ),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u →
        ContDiff ℝ ∞ ψ → Function.Bijective ψ → ψ '' (Γ₀ : Set ℂ) = Γ →
        (∀ z : ℂ, r₁ ≤ ‖z‖ → ψ z = z) →
        (∀ k ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ k (fun x => ψ x - x) z‖ ≤ κ₀) →
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖u (ψ z) - u₀ z‖ ≤ κ₀ * ‖u₀ z‖ ∧
          cylWeight Γ₀ z * ‖fderiv ℝ (fun x => u (ψ x)) z - fderiv ℝ u₀ z‖ ≤ κ₀ * ‖u₀ z‖) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < κ₀) →
        ∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k (fun x => u (ψ x)) z‖ ≤ K * ‖u₀ z‖ := by
  sorry

end FiniteEnergyPlane
