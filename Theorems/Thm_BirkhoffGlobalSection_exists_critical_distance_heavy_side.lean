import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Theorems.Thm_BirkhoffGlobalSection_inner_collinear_polynomial_root_is_equilibrium
import Theorems.Thm_BirkhoffGlobalSection_inner_lagrange_minimizes_critical_energy
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

section




namespace BirkhoffGlobalSection.LaunchBound

-- part KOL_crit
section
open Set

/-- The distance from the heavy primary to the inner Lagrange point: its equation and the first critical value. -/
private theorem exists_critical_distance {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) :
    ∃ d : ℝ, 1 / 2 ≤ d ∧ d < 1 ∧ μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3) ∧
      (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + μ ^ 2 / 2 + μ = -firstCriticalValue μ := by
  have hc : ContinuousOn (fun d : ℝ => μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (1 - d) ^ 2 * (1 - d ^ 3)) (Icc (1 / 2) 1) := by fun_prop
  obtain ⟨d, ⟨hd, hd1⟩, h0⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by norm_num; linarith, by norm_num; exact hμ0.le⟩)
  have h0 : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) - (1 - d) ^ 2 * (1 - d ^ 3) = 0 := h0
  have hd1' : d < 1 := by
    rcases hd1.eq_or_lt with e | e
    · rw [e] at h0; norm_num at h0; exact absurd h0 hμ0.ne'
    · exact e
  refine ⟨d, hd, hd1', by linarith, ?_⟩
  have hμ1 : μ < 1 := by linarith
  have hL := inner_collinear_polynomial_root_is_equilibrium μ hμ0 hμ1 (d - μ) (by linarith) (by linarith) (by linear_combination h0)
  have hleast : IsLeast (criticalValueSet μ) (jacobiHamiltonian μ (![d - μ, 0, 0, -(d - μ)] : Phase)) :=
    ⟨⟨_, hL.1, hL.2.1, rfl⟩, inner_lagrange_minimizes_critical_energy μ hμ0 hμ1 _ hL⟩
  have hval : jacobiHamiltonian μ (![d - μ, 0, 0, -(d - μ)] : Phase) = firstCriticalValue μ := hleast.csInf_eq.symm
  rw [← hval]
  have s1 : Real.sqrt ((d - μ + μ) ^ 2 + 0 ^ 2) = d := by
    rw [show (d - μ + μ) ^ 2 + (0:ℝ) ^ 2 = d ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
  have s2 : Real.sqrt ((d - μ - 1 + μ) ^ 2 + 0 ^ 2) = 1 - d := by
    rw [show (d - μ - 1 + μ) ^ 2 + (0:ℝ) ^ 2 = (1 - d) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)
  have e : jacobiHamiltonian μ (![d - μ, 0, 0, -(d - μ)] : Phase)
      = (0 ^ 2 + (-(d - μ)) ^ 2) / 2 + (d - μ) * (-(d - μ)) - 0 * 0 - (1 - μ) / d - μ / (1 - d) := by
    simp only [jacobiHamiltonian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [s1, s2]
  rw [e]
  have h1 : 1 - d ≠ 0 := by linarith
  have h2 : d ≠ 0 := by linarith
  field_simp
  ring

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) :
    ∃ d : ℝ, 1 / 2 ≤ d ∧ d < 1 ∧ μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3) ∧
      (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + μ ^ 2 / 2 + μ = -firstCriticalValue μ :=
  LaunchBound.exists_critical_distance hμ0 hμ

end

namespace BirkhoffGlobalSection

/-- For `0 < μ ≤ 1/2` the first critical value is given by the distance `d ∈ [1/2, 1)` of the inner equilibrium from the primary of mass `1 - μ`. -/
theorem exists_critical_distance_heavy_side {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) :
    ∃ d : ℝ, 1 / 2 ≤ d ∧ d < 1 ∧ μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3) ∧
      (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + μ ^ 2 / 2 + μ = -firstCriticalValue μ := by
  first
  | exact _root_.solution hμ0 hμ
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
