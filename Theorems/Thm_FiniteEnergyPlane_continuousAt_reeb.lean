import Definitions.Def_FiniteEnergyPlane_OpenBook
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_reeb_spec

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem continuousAt_reeb_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContinuousAt (reeb H) x := by
  have hg : Continuous (grad H) := by
    refine continuous_pi fun k => ?_
    exact ((hH.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hj : Continuous (fun x : V n => j0 x) := by
    refine continuous_pi fun k => ?_
    unfold j0
    by_cases hk : (k : ℕ) % 2 = 0
    · simp only [hk, dif_pos]; fun_prop
    · simp only [hk, dif_neg, not_false_iff]; fun_prop
  have hh : Continuous (hamVF H) := hj.comp hg
  have hl : Continuous (fun x : V n => liouville x (hamVF H x)) := by
    unfold liouville omega0 dot
    refine (continuous_finsetSum _ fun k _ => ?_).div_const _
    exact ((continuous_apply k).comp hj).mul ((continuous_apply k).comp hh)
  refine (hl.continuousAt.inv₀ ?_).smul hh.continuousAt
  exact (reeb_spec H hH _ hx).1.ne'

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContinuousAt (reeb H) x :=
  continuousAt_reeb_aux H hH x hx

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The Reeb field formula is continuous at points of `S`. -/
theorem continuousAt_reeb {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContinuousAt (reeb H) x := by
  first
  | exact _root_.solution H hH x hx
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
