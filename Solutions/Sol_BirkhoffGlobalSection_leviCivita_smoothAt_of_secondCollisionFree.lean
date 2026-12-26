import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Mathlib.Tactic.FunProp

open BirkhoffGlobalSection
open scoped ContDiff

theorem solution (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    ContDiffAt ℝ ∞ (leviCivitaHamiltonian μ c) s := by
  unfold leviCivitaHamiltonian wNormSq zNormSq secondCollisionDistanceSq
  unfold secondCollisionDistanceSq at hD
  have hrad_ne : (2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2 ≠ 0 := ne_of_gt hD
  have hden : Real.sqrt ((2 * (s 0 ^ 2 - s 1 ^ 2) - 1) ^ 2 + (4 * s 0 * s 1) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hD)
  fun_prop
