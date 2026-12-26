import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Interior derivative bounds that are uniform in a smooth family of structures. Let `J p` be a smooth family of compatible complex structures
on `ξ`, `‖p₀‖ < δ`, `K₀ ⊆ V n \ {0}` compact, `C` a constant and `m ∈ ℕ`. There are `κ > 0` and `M` such that every `C¹` map `v` of the open unit disk
into `K₀` that is `J̃_p`-holomorphic for some `p` with `‖p - p₀‖ < κ` and satisfies `‖Dv‖ ≤ C` has `‖Dᵏ v(0)‖ ≤ M` for `k ≤ m`. -/
theorem exists_bound_iteratedFDeriv_jtilde_family {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K₀ : Set (V n)) (hK₀ : IsCompact K₀) (hK₀0 : (0 : V n) ∉ K₀) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ v : ℂ → V n,
      ContDiffOn ℝ 1 v (ball 0 1) → JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) v →
      MapsTo v (ball 0 1) K₀ → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ ≤ C) →
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k v 0‖ ≤ M := by
  sorry

end FiniteEnergyPlane
