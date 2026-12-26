import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Theorems.Thm_FiniteEnergyPlane_memLp_four_diskMeasure_of_continuousOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem diskJet2_coeFn_ae_eq_aux (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    ((diskJet2 v).1 : ℂ → V 1) =ᵐ[diskMeasure] v ∧
    ((diskJet2 v).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v ∧
    ((diskJet2 v).2.2 : ℂ → ℂ [×2]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 2 v := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)
  have key : ∀ j : ℕ, MemLp (iteratedFDeriv ℝ j v) 4 diskMeasure := by
    intro j
    refine (memLp_four_diskMeasure_of_continuousOn
      (iteratedFDerivWithin ℝ j v (closedBall 0 1))
      (hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hu)).ae_eq ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_
    exact iteratedFDerivWithin_eq_iteratedFDeriv hu
      ((hv.contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le (by exact_mod_cast le_top))
      (ball_subset_closedBall hz)
  have h : ∀ {X : Type} [NormedAddCommGroup X] (f : ℂ → X), MemLp f 4 diskMeasure →
      (diskLpOrZero f : ℂ → X) =ᵐ[diskMeasure] f := by
    intro X _ f hf
    rw [diskLpOrZero, dif_pos hf]
    exact hf.coeFn_toLp
  exact ⟨h v (memLp_four_diskMeasure_of_continuousOn v hv.continuousOn), h _ (key 1), h _ (key 2)⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    ((diskJet2 v).1 : ℂ → V 1) =ᵐ[diskMeasure] v ∧
    ((diskJet2 v).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v ∧
    ((diskJet2 v).2.2 : ℂ → ℂ [×2]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 2 v :=
  diskJet2_coeFn_ae_eq_aux v hv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For `v` smooth on the closed unit disk, the three components of the `L⁴` 2-jet `diskJet2 v` are
almost everywhere equal on the open disk to `v`, `Dv` and `D²v`. -/
theorem diskJet2_coeFn_ae_eq (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    ((diskJet2 v).1 : ℂ → V 1) =ᵐ[diskMeasure] v ∧
    ((diskJet2 v).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v ∧
    ((diskJet2 v).2.2 : ℂ → ℂ [×2]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 2 v := by
  first
  | exact _root_.solution v hv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
