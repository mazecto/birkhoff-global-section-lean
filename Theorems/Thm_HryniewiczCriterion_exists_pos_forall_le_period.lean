import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Theorems.Thm_HryniewiczCriterion_exists_subseq_tendsto_periodicOrbit_of_period_le

section


open Filter Topology Set MeasureTheory
open scoped ContDiff
open scoped ContDiff NNReal

namespace HryniewiczCriterion

/-- the periods of orbits on one level are bounded below -/
private theorem exists_pos_forall_le_period_aux (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ a > 0, ∀ R : PeriodicOrbit H, a ≤ R.T := by
  by_contra hc
  push Not at hc
  choose R hR using fun k : ℕ => hc (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨P, φ, hφ, hT, -⟩ := exists_subseq_tendsto_periodicOrbit_of_period_le H hS (fun _ => H)
    (fun _ => hS) (fun m K _ u hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu) R 1
    (fun k => (hR k).le.trans (by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]))
  have h0 : Tendsto (fun j => (R (φ j)).T) atTop (𝓝 0) :=
    squeeze_zero (fun j => (R _).T_pos.le) (fun j => (hR _).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact P.T_pos.ne' (tendsto_nhds_unique hT h0)

end HryniewiczCriterion

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ a > 0, ∀ R : PeriodicOrbit H, a ≤ R.T :=
  exists_pos_forall_le_period_aux H hS

end

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace HryniewiczCriterion

/-- The periods of the periodic orbits on a strictly star-shaped level are bounded below by a positive number. -/
theorem exists_pos_forall_le_period (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H) :
    ∃ a > 0, ∀ R : PeriodicOrbit H, a ≤ R.T := by
  first
  | exact _root_.solution H hS
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
