import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

/-- A `C^l` map `A : ℝ → ℂ` near `0` with `A 0 ≠ 0` has, on a smaller interval around `0`, a `C^l`
logarithm: `exp (f s) = A s`. -/
theorem exists_contDiffOn_log_eq {l : ℕ} {η : ℝ} (hη : 0 < η) {A : ℝ → ℂ} (hA : ContDiffOn ℝ l A (ball 0 η))
    (hA0 : A 0 ≠ 0) : ∃ ρ > 0, ρ ≤ η ∧ ∃ f : ℝ → ℂ, ContDiffOn ℝ l f (ball 0 ρ) ∧
      ∀ s ∈ ball (0 : ℝ) ρ, Complex.exp (f s) = A s := by
  sorry

end FiniteEnergyPlane
