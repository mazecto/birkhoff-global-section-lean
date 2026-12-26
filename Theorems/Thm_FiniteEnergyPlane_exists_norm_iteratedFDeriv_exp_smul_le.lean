import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The map `(a, x) ↦ e^{2a} x` has `i`-th derivative of size `O(e^{2a})` at points with `x ∈ S`. -/
theorem exists_norm_iteratedFDeriv_exp_smul_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (i : ℕ) :
    ∃ K : ℝ, ∀ a : ℝ, ∀ x ∈ energySurface H,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) (a, x)‖ ≤
        K * Real.exp (2 * a) := by
  sorry

end FiniteEnergyPlane
