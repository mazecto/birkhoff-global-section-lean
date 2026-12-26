import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.3 (existence part). Let `P` be a periodic Reeb orbit of
Conley–Zehnder index at least `3`, `y` a Reeb trajectory and `u₀ ∈ Λ({y t₀}, P)`. For every `l ≥ 1`
there are `ε > 0` and a `C^l` family `U` on `(t₀ - ε, t₀ + ε) × ℂ` with `U(t₀, ·) = u₀` and
`U(t, ·) ∈ Λ({y t}, P)` whose map `pageMap H U` has injective derivative at every point of
`(t₀ - ε, t₀ + ε) × ℂ`. -/
theorem exists_pageFamily_injective_fderiv (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (t₀ : ℝ) (u₀ : ℂ → V 1) (hu₀ : u₀ ∈ embeddedFastPlaneSet H J P {y t₀} γ)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ U : ℝ × ℂ → V 1, IsPageFamilyOn H J P γ y l (ball t₀ ε) U ∧
      (∀ z, U (t₀, z) = u₀ z) ∧
      ∀ p ∈ ball t₀ ε ×ˢ (Set.univ : Set ℂ), Function.Injective (fderiv ℝ (pageMap H U) p) := by
  sorry

end FiniteEnergyPlane
