import Mathlib

namespace FiniteEnergyPlane

open scoped Real

/-- A continuous path that stays within distance `1` of `e^{iψ}`, where `ψ` increases by at
least `3π`, passes through the positive real axis after its initial time. -/
theorem exists_mem_Ioc_pos_of_norm_sub_exp_lt (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℂ) (ψ : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc a b)) (hψ : ContinuousOn ψ (Set.Icc a b))
    (hclose : ∀ σ ∈ Set.Icc a b, ‖g σ - Complex.exp ((ψ σ : ℂ) * Complex.I)‖ < 1)
    (hinc : ψ a + 3 * π ≤ ψ b) :
    ∃ σ ∈ Set.Ioc a b, 0 < (g σ).re ∧ (g σ).im = 0 := by
  sorry

end FiniteEnergyPlane
