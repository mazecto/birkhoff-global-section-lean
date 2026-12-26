import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 17 (the family). Let `e` embed the disk of radius `ρ > 1` into `S` with exactly
one characteristic zero `z₀` there, positive and nicely elliptic, and let `u₀` be an embedded
`J̃₀`-holomorphic disk whose boundary loop is `t ↦ e (c₀ t)` with `c₀` in the open unit disk, winding once
around `z₀`. Assume that the linearization of `u ↦ ∂ₛu + J̃₀(u) ∂ₜu` at `u₀`, on smooth vector fields along
`u₀` tangent to `e` along the boundary, is onto the smooth maps on the closed unit disk, and let `ξ` be a
smooth vector field along `u₀`, tangent to `e` along the boundary, in the kernel of this linearization.
Then for every `l` and every `δ > 0` there are `ε > 0` and a `C^l` map `Φ` on `(-ε, ε) × D̄` with
`Φ(0, ·) = u₀` and `∂_τ Φ(0, ·) = ξ` such that every `Φ(τ, ·)` is smooth on the closed unit disk,
`J̃₀`-holomorphic on the open disk, has boundary loop `t ↦ e (c t)` for a continuous loop `c` in the open
unit disk uniformly `δ`-close to `c₀`, and is, together with its derivative (within the closed disk),
uniformly `δ`-close to `u₀` and its derivative on the closed disk. -/
theorem exists_holoDisk_family_of_linearization_onto (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (ξ : ℂ → V 1) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξb : ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξk : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0)
    (l : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
      ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
        ContDiffOn ℝ ∞ (fun z => Φ (τ, z)) (closedBall 0 1) ∧
        JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (τ, z)) ∧
        Continuous c ∧
        (∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Φ (τ, ccwLoop 1 t) = e (c t) ∧ ‖c t - c₀ t‖ ≤ δ) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖Φ (τ, z) - u₀ z‖ ≤ δ ∧
          ‖fderivWithin ℝ (fun z => Φ (τ, z)) (closedBall 0 1) z -
            fderivWithin ℝ u₀ (closedBall 0 1) z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
