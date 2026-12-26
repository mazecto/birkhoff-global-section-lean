import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

/-- **Cutoffs at the punctures with bounded weighted derivatives of all orders.** For a finite set
`Γ₀ ⊂ ℂ` there are smooth functions `χ k : ℂ → ℝ` (`k : ℕ`) with values in `[0, 1]`, each vanishing on
a neighbourhood of `Γ₀`, such that at every `z ∉ Γ₀` eventually `χ k = 1` near `z`, and such that for
every order `n` the quantity `cylWeight Γ₀ z ^ n * ‖D^n (χ k) z‖` is bounded on the open unit disk
uniformly in `k`. -/
theorem exists_cutoff_cylWeight_iteratedFDeriv (Γ₀ : Finset ℂ) :
    ∃ χ : ℕ → ℂ → ℝ,
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1) ∧
      (∀ k, ∃ r > 0, ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → χ k z = 0) ∧
      (∀ z : ℂ, z ∉ Γ₀ → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
        cylWeight Γ₀ z ^ n * ‖iteratedFDeriv ℝ n (χ k) z‖ ≤ C := by
  sorry

end FiniteEnergyPlane
