import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.Thm_FiniteEnergyPlane_energy_comp_mul

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem isFiniteEnergyCurve_comp_mul_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (A : ℂ) (hA : A ≠ 0) :
    IsFiniteEnergyCurve H J Set.univ (fun z => u (A * z)) := by
  have hs : ContDiff ℝ ∞ u := contDiffOn_univ.1 hu.1
  have hm : ContDiff ℝ ∞ (fun z : ℂ => A * z) := contDiff_const.mul contDiff_id
  have ha : Differentiable ℝ (fun z => aCoord H (u z)) := fun z =>
    ((contDiffAt_aCoord_proj H hH (u z) (hu.2.1 z trivial)).1.comp z hs.contDiffAt).differentiableAt
      (by simp)
  have hp : Differentiable ℝ (fun z => proj H (u z)) := fun z =>
    ((contDiffAt_aCoord_proj H hH (u z) (hu.2.1 z trivial)).2.comp z hs.contDiffAt).differentiableAt
      (by simp)
  refine ⟨contDiffOn_univ.2 (hs.comp hm), fun z _ => hu.2.1 _ trivial, ?_, ?_⟩
  · exact isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) Set.univ Set.univ u hu.2.2.1
      (fun z hz => (jtilde_isAlmostComplexOn H hH J hJ).1.2.2 _ (hu.2.1 z hz)) (fun z => A * z)
      (fun z _ => ⟨by fun_prop, trivial⟩)
  · rw [energy_comp_mul H u A hA ha hp _ MeasurableSet.univ]
    refine lt_of_le_of_lt ?_ hu.2.2.2
    unfold energy
    exact iSup_mono fun φ => iSup_mono fun _ => lintegral_mono_set (Set.subset_univ _)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (A : ℂ) (hA : A ≠ 0) :
    IsFiniteEnergyCurve H J Set.univ (fun z => u (A * z)) :=
  isFiniteEnergyCurve_comp_mul_aux H hH J hJ u hu A hA

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- If `u` is a finite-energy `J̃`-holomorphic plane and `A ∈ ℂ` is nonzero, then `z ↦ u (A z)` is a
finite-energy `J̃`-holomorphic plane. -/
theorem isFiniteEnergyCurve_comp_mul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J Set.univ u) (A : ℂ) (hA : A ≠ 0) :
    IsFiniteEnergyCurve H J Set.univ (fun z => u (A * z)) := by
  first
  | exact _root_.solution H hH J hJ u hu A hA
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
