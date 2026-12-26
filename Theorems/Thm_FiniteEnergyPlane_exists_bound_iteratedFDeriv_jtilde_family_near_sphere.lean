import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Derivative bounds near the boundary circle that are uniform in a smooth family of structures. Let `e` embed the disk of radius `ρ > 1` into `S`,
`K ⊆ B_ρ` compact without zeros of the characteristic field of `e`, `J p` a smooth family of compatible complex structures on `ξ`, `‖p₀‖ < δ`,
`r₂ < 1`, `C` a constant and `m ∈ ℕ`. There are `κ > 0`, `r₃ < 1` and `M` such that: if `u` is smooth on `r₂ < |z| ≤ 1`, `J̃_p`-holomorphic with `‖Du‖ ≤ C` on
`r₂ < |z| < 1` for some `p` with `‖p - p₀‖ < κ`, and maps the unit circle into `e(K)`, then `‖Dᵏ u(z)‖ ≤ M` for `k ≤ m` and `r₃ ≤ |z| < 1`. -/
theorem exists_bound_iteratedFDeriv_jtilde_family_near_sphere (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hKc : ∀ z ∈ K, charField e z ≠ 0)
    (r₂ : ℝ) (hr₂ : r₂ < 1) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ r₃ < (1 : ℝ), ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ u : ℂ → V 1,
      ContDiffOn ℝ ∞ u {z | r₂ < ‖z‖ ∧ ‖z‖ ≤ 1} →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) {z | r₂ < ‖z‖ ∧ ‖z‖ < 1} u →
      (∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K) →
      (∀ z : ℂ, r₂ < ‖z‖ → ‖z‖ < 1 → ‖fderiv ℝ u z‖ ≤ C) →
      ∀ k ≤ m, ∀ z : ℂ, r₃ ≤ ‖z‖ → ‖z‖ < 1 → ‖iteratedFDeriv ℝ k u z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
