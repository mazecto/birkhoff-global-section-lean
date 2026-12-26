import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Let `S = H⁻¹(1)` be strictly star-shaped and `J` a smooth family `p ↦ J p` with `J p₀` a compatible complex
structure on `ξ`. There are `m > 0`, `B` and `b > 0` such that for `‖p - p₀‖ < b`, `q ∈ S` and `y ∈ ξ_q`,
`m ‖y‖² ≤ ω₀(y, J p q y)` and `‖J p q y‖ ≤ B ‖y‖`. -/
theorem exists_uniform_tame_of_contDiff_family {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2))
    (p₀ : Λ) (hp₀ : IsCompatibleXiStructure H (J p₀)) :
    ∃ m B b : ℝ, 0 < m ∧ 0 < b ∧ ∀ p : Λ, ‖p - p₀‖ < b → ∀ x ∈ energySurface H, ∀ y : V n,
      IsInXi H x y → m * ‖y‖ ^ 2 ≤ omega0 y (J p x y) ∧ ‖J p x y‖ ≤ B * ‖y‖ := by
  sorry

end FiniteEnergyPlane
