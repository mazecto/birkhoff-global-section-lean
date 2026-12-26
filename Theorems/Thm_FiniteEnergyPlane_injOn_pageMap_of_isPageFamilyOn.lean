import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.2. Let `P` be a periodic Reeb orbit of Conley–Zehnder
index at least `3`, `y` a Reeb trajectory, `I ⊆ ℝ` open and `U` a `C^l` family (`l ≥ 1`) on `I × ℂ`
with `U(t, ·) ∈ Λ({y t}, P)` for every `t ∈ I`. Then every `t₀ ∈ I` has a neighbourhood
`(t₀ - ε, t₀ + ε) ⊆ I` on whose product with `ℂ` the map `pageMap H U` is injective. -/
theorem injOn_pageMap_of_isPageFamilyOn (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I : Set ℝ) (hI : IsOpen I) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    ∃ ε > 0, ball t₀ ε ⊆ I ∧ Set.InjOn (pageMap H U) (ball t₀ ε ×ˢ Set.univ) := by
  sorry

end FiniteEnergyPlane
