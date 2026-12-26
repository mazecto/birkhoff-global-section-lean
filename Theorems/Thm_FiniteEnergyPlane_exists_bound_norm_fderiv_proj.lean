import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj

section




/-!
# The derivative of the radial projection is bounded on closed annuli
-/

namespace FiniteEnergyPlane

open Metric Set

private theorem exists_bound_norm_fderiv_proj_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (a b : ℝ) (ha : 0 < a) :
    ∃ N : ℝ, ∀ y : V n, a ≤ ‖y‖ → ‖y‖ ≤ b → ‖fderiv ℝ (proj H) y‖ ≤ N := by
  set K : Set (V n) := closedBall 0 b ∩ {y | a ≤ ‖y‖} with hK_def
  have hK : IsCompact K :=
    (isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn (fderiv ℝ (proj H)) K := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0
      have := hy.2
      simp only [mem_setOf_eq, h0, norm_zero] at this
      linarith
    have hp : ContDiffAt ℝ 1 (proj H) y :=
      (contDiffAt_aCoord_proj H hH y hy0).2.of_le (by exact_mod_cast le_top)
    exact ((hp.fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨N, fun y hay hyb => hN y ⟨?_, hay⟩⟩
  simpa [mem_closedBall, dist_zero_right] using hyb

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (a b : ℝ) (ha : 0 < a) :
    ∃ N : ℝ, ∀ y : V n, a ≤ ‖y‖ → ‖y‖ ≤ b → ‖fderiv ℝ (proj H) y‖ ≤ N :=
  exists_bound_norm_fderiv_proj_aux H hH a b ha

end

namespace FiniteEnergyPlane

open Metric Set

/-- The derivative of the radial projection to a strictly star-shaped level is bounded on every
closed annulus `a ≤ ‖y‖ ≤ b` with `a > 0`. -/
theorem exists_bound_norm_fderiv_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (a b : ℝ) (ha : 0 < a) :
    ∃ N : ℝ, ∀ y : V n, a ≤ ‖y‖ → ‖y‖ ≤ b → ‖fderiv ℝ (proj H) y‖ ≤ N := by
  first
  | exact _root_.solution H hH a b ha
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
