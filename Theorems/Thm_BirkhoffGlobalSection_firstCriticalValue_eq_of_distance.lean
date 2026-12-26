import Definitions.Def_BirkhoffGlobalSection
import Theorems.Thm_BirkhoffGlobalSection_inner_lagrange_realizes_first_critical_value
import Theorems.Thm_BirkhoffGlobalSection_jacobi_critical_momentum

section




namespace BirkhoffGlobalSection.CritVal

open BirkhoffGlobalSection

private theorem val_aux (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      -2 * firstCriticalValue μ + μ * (1 - μ) =
        (1 - μ) * (d ^ 2 + 2 / d) + μ * ((1 - d) ^ 2 + 2 / (1 - d)) := by
  obtain ⟨L, ⟨hfree, hcrit, hlo, hhi, haxis⟩, hval⟩ := inner_lagrange_realizes_first_critical_value μ hμ0 hμ1
  have hm := jacobi_critical_momentum μ L hcrit
  obtain ⟨h2, h3⟩ := hm
  refine ⟨L 0 + μ, by linarith, by linarith, ?_⟩
  rw [← hval]
  unfold jacobiHamiltonian
  have s1 : Real.sqrt ((L 0 + μ) ^ 2 + L 1 ^ 2) = L 0 + μ := by
    rw [haxis]; simpa using Real.sqrt_sq (by linarith : 0 ≤ L 0 + μ)
  have s2 : Real.sqrt ((L 0 - 1 + μ) ^ 2 + L 1 ^ 2) = 1 - (L 0 + μ) := by
    rw [haxis, show (L 0 - 1 + μ) ^ 2 + (0 : ℝ) ^ 2 = (1 - (L 0 + μ)) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [s1, s2, h2, h3, haxis]
  ring

end BirkhoffGlobalSection.CritVal

open BirkhoffGlobalSection

private theorem solution (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      -2 * firstCriticalValue μ + μ * (1 - μ) =
        (1 - μ) * (d ^ 2 + 2 / d) + μ * ((1 - d) ^ 2 + 2 / (1 - d)) :=
  BirkhoffGlobalSection.CritVal.val_aux μ hμ0 hμ1

end

namespace BirkhoffGlobalSection

/-- The first critical value in terms of the distance `d` from the primary of mass `1 - μ` to the inner
Lagrange point. -/
theorem firstCriticalValue_eq_of_distance (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      -2 * firstCriticalValue μ + μ * (1 - μ) =
        (1 - μ) * (d ^ 2 + 2 / d) + μ * ((1 - d) ^ 2 + 2 / (1 - d)) := by
  first
  | exact _root_.solution μ hμ0 hμ1
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
