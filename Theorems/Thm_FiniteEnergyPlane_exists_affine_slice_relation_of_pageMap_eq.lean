import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `U` be a `C^l` family on `I × ℂ` with `U(t, ·) ∈ Λ({y t}, P)` for `t ∈ I`, where
`μ_CZ(P) ≥ 3`. If `pageMap H U (s, z) = pageMap H U (s', z')` with `s, s' ∈ I`, then, after
possibly exchanging `s` and `s'` (giving `σ, σ'`), there are `c ∈ ℝ` and `A, B ∈ ℂ` with
`A ≠ 0`, `|A| ≤ 1` and `U(σ, A w + B) = e^{2c} U(σ', w)` for all `w`. -/
theorem exists_affine_slice_relation_of_pageMap_eq (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1)
    (l : ℕ) (I : Set ℝ) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (s s' : ℝ) (hs : s ∈ I) (hs' : s' ∈ I) (z z' : ℂ)
    (he : pageMap H U (s, z) = pageMap H U (s', z')) :
    ∃ (σ σ' c : ℝ) (A B : ℂ), ((σ = s ∧ σ' = s') ∨ (σ = s' ∧ σ' = s)) ∧ A ≠ 0 ∧ ‖A‖ ≤ 1 ∧
      ∀ w, U (σ, A * w + B) = Real.exp (2 * c) • U (σ', w) := by
  sorry

end FiniteEnergyPlane
