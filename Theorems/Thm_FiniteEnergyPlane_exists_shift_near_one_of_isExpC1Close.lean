import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: closeness of punctured disks on their ends in planar coordinates.
Let `(p₀, Γ₀, u₀)` be an embedded punctured `J̃`-holomorphic disk with negative nondegenerate ends. There is `r₀ > 0`, and for
`0 < r ≤ r₀`, `α > 0`, `μ > 0` an `ε > 0`, such that for every disk `(p, Γ, u)` with `IsExpC1Close H r α ε Γ u Γ₀ u₀` there is a
bijection `σ : Γ ≃ Γ₀` moving each puncture by less than `μ` for which the symplectization coordinates of `u` and `u₀` and their
first derivatives are `μ`-close at distance at least `r` from `Γ ∪ Γ₀`, and at every `z ∈ Γ` there is `l ∈ ℂ` with `‖l - 1‖ < μ`
such that for `0 < ‖ζ‖ < 2r` the symplectization coordinates of `u (z + ζ)` and `u₀ (σ z + l ζ)` differ by at most
`μ ‖ζ‖ ^ (α / 2π)`, and `‖ζ‖` times the difference of their derivatives in `ζ` is at most `μ ‖ζ‖ ^ (α / 2π)`. -/
theorem exists_shift_near_one_of_isExpC1Close (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (p₀ : Λ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ α : ℝ, 0 < α → ∀ μ : ℝ, 0 < μ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        ∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < μ) ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
            dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < μ ∧
              ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
                  fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < μ) ∧
          ∀ z : Γ, ∃ l : ℂ, ‖l - 1‖ < μ ∧ ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 2 * r →
            dist (symplCoord H (u (z + ζ))) (symplCoord H (u₀ (σ z + l * ζ))) ≤
              μ * ‖ζ‖ ^ (α / (2 * π)) ∧
            ‖ζ‖ * ‖fderiv ℝ (fun x => symplCoord H (u (z + x))) ζ -
              fderiv ℝ (fun x => symplCoord H (u₀ (σ z + l * x))) ζ‖ ≤
              μ * ‖ζ‖ ^ (α / (2 * π)) := by
  sorry

end FiniteEnergyPlane
