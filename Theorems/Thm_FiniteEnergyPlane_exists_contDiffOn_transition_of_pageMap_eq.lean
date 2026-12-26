import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` have Conley–Zehnder index at least `3`, `y` a Reeb trajectory, `I ⊆ ℝ` open and `U` a
`C^l` family (`l ≥ 1`) along `y` on `I × ℂ` such that `pageMap H U` has injective derivative and is
positive against the Reeb field. If the leaves at `t₀, t₁ ∈ I` share a point, then near `t₀` there
are `C^l` functions `β, c, A, B` with `β(t₀) = t₁`, `β' > 0`, `A ≠ 0` and
`U(s, z) = e^{2 c(s)} U(β(s), A(s) z + B(s))`. -/
theorem exists_contDiffOn_transition_of_pageMap_eq (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I : Set ℝ) (hI : IsOpen I) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U)
    (hinj : ∀ p ∈ I ×ˢ (Set.univ : Set ℂ), Function.Injective (fderiv ℝ (pageMap H U) p))
    (hpos : ∀ p ∈ I ×ˢ (Set.univ : Set ℂ), IsReebPositiveAt H U p)
    (t₀ t₁ : ℝ) (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) (z₀ z₁ : ℂ)
    (h01 : pageMap H U (t₀, z₀) = pageMap H U (t₁, z₁)) :
    ∃ η > 0, ball t₀ η ⊆ I ∧ ∃ (β c : ℝ → ℝ) (A B : ℝ → ℂ),
      ContDiffOn ℝ l β (ball t₀ η) ∧ ContDiffOn ℝ l c (ball t₀ η) ∧
      ContDiffOn ℝ l A (ball t₀ η) ∧ ContDiffOn ℝ l B (ball t₀ η) ∧ β t₀ = t₁ ∧
      ∀ s ∈ ball t₀ η, β s ∈ I ∧ 0 < deriv β s ∧ A s ≠ 0 ∧
        ∀ z, U (s, z) = Real.exp (2 * c s) • U (β s, A s * z + B s) := by
  sorry

end FiniteEnergyPlane
