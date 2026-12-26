import Definitions.Def_FiniteEnergyPlane_Fredholm
import Theorems.Thm_FiniteEnergyPlane_injective_proj_of_isEmbeddedPlane
import Theorems.Thm_FiniteEnergyPlane_exists_ne_proj_eq_of_proj_mem_range

section




/-! Hryniewicz (2012) Lemma 6.24 from its two children. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem proj_not_mem_range_of_isFastPlane_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∀ z, proj H (u z) ∉ Set.range P.x := by
  intro z₀ hz₀
  obtain ⟨z, w, hne, heq⟩ :=
    exists_ne_proj_eq_of_proj_mem_range H hH J hJ P u hu huP z₀ hz₀
  exact hne (injective_proj_of_isEmbeddedPlane H hH J hJ P u hu huP hue heq)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∀ z, proj H (u z) ∉ Set.range P.x :=
  FiniteEnergyPlane.proj_not_mem_range_of_isFastPlane_aux H hH J hJ P u hu huP hue

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 6.24. Let `u` be an embedded fast finite-energy plane
asymptotic to `P` at `∞`, where the Conley–Zehnder index of `P` is at least `3`. Then `u` does not
meet the cone `ℝ × x(ℝ)`: `proj H (u z) ∉ x(ℝ)` for every `z`. -/
theorem proj_not_mem_range_of_isFastPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) :
    ∀ z, proj H (u z) ∉ Set.range P.x := by
  first
  | exact _root_.solution H hH J hJ P hcz u hu huP hue
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
