import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff

section




/-!
# Differentiability of the symplectization structure at a point
-/

namespace FiniteEnergyPlane

open scoped ContDiff

private theorem differentiableAt_jtilde_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y := by
  have e : Jtilde H J = fun y => (J (proj H y)).comp
      (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y - Jtilde H (fun _ => 0) y) +
        Jtilde H (fun _ => 0) y := by
    funext y
    have h := sub_eq_iff_eq_add.1 (jtilde_sub_jtilde_eq_comp H J (fun _ => 0) y)
    rw [h, sub_zero]
  rw [e]
  have hp : DifferentiableAt ℝ (proj H) y :=
    (contDiffAt_aCoord_proj H hH y hy).2.differentiableAt (by simp)
  have hn : {y : V 1 | y ≠ 0} ∈ nhds y := isOpen_ne.mem_nhds hy
  have h1 : DifferentiableAt ℝ (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1))) y :=
    ((contDiffOn_jtilde_of_contDiff H hH _ contDiff_const).contDiffAt hn).differentiableAt
      (by simp)
  have h2 : DifferentiableAt ℝ (Jtilde H (fun _ => (0 : V 1 →L[ℝ] V 1))) y :=
    ((contDiffOn_jtilde_of_contDiff H hH _ contDiff_const).contDiffAt hn).differentiableAt
      (by simp)
  exact ((hJ.comp y hp).clm_comp (h1.sub h2)).add h2

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y :=
  differentiableAt_jtilde_aux H hH J y hy hJ

end

namespace FiniteEnergyPlane

/-- The symplectization structure `Jtilde H J` is differentiable at every `y ≠ 0` at whose radial
projection `proj H y` the field `J` is differentiable. -/
theorem differentiableAt_jtilde (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y := by
  first
  | exact _root_.solution H hH J y hy hJ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
