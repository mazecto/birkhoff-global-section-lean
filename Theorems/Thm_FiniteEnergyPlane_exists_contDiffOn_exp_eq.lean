import Mathlib

namespace FiniteEnergyPlane

open Filter Topology MeasureTheory
open scoped ContDiff Real

/-- A map `ρ : ℝ → ℂ` that is `C^l` (`l ≥ 1`) on an open convex set `S ⊆ ℝ` and takes values in
the unit circle has a `C^l` angle function: there is `θ`, `C^l` on `S`, with
`ρ t = exp (2π i θ t)` for every `t ∈ S`. -/
theorem exists_contDiffOn_exp_eq {l : ℕ} (hl : 1 ≤ l) {S : Set ℝ} (hS : IsOpen S)
    (hSc : Convex ℝ S) {ρ : ℝ → ℂ} (hρ : ContDiffOn ℝ l ρ S) (hρ1 : ∀ t ∈ S, ‖ρ t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ l θ S ∧
      ∀ t ∈ S, Complex.exp (((2 * π * θ t : ℝ) : ℂ) * Complex.I) = ρ t := by
  sorry

end FiniteEnergyPlane
