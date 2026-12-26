import Definitions.Def_FiniteEnergyPlane_Winding

open Metric MeasureTheory Filter Topology
open scoped NNReal

namespace FiniteEnergyPlane

/-- Let `g : ℂ → ℂ` be Lipschitz on `ball z₀ ρ` with `|∂ₛg + i ∂ₜg| ≤ M |g|` almost everywhere there. If
`g z₀ = 0` and `g` takes nonzero values arbitrarily close to `z₀`, then `z₀` is an isolated zero of `g` and the
loops `t ↦ g (z₀ + ρ' e^{2πit})` on all small circles have the same winding number `m ≥ 1`. -/
theorem exists_hasLoopWind_of_lipschitzOnWith_norm_dbar_le (g : ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (K : ℝ≥0) (hg : LipschitzOnWith K g (ball z₀ ρ)) (M : ℝ)
    (hM : ∀ᵐ z ∂(volume.restrict (ball z₀ ρ)),
      ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖)
    (hg₀ : g z₀ = 0) (hfreq : ∃ᶠ z in 𝓝 z₀, g z ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ r > (0 : ℝ), r ≤ ρ ∧ (∀ z ∈ ball z₀ r, z ≠ z₀ → g z ≠ 0) ∧
      ∀ ρ' ∈ Set.Ioo 0 r, HasLoopWind (fun t => g (z₀ + ccwLoop ρ' t)) m := by
  sorry

end FiniteEnergyPlane
