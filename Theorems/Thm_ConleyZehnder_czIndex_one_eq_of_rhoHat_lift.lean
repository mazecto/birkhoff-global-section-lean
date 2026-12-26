import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- For a path `ψ ∈ SP(1)` and a continuous argument `θ` of `ρ̂ ∘ ψ`: if `tr ψ(1) > 2` and the
increment of `θ` lies within `π/2` of `2πk`, then `μ_CZ(ψ) = 2k`; if `tr ψ(1) < 2` and the
increment of `θ` lies in `(2πk, 2πk + 2π)`, then `μ_CZ(ψ) = 2k + 1`. -/
theorem czIndex_one_eq_of_rhoHat_lift (ψ : C(unitInterval, Mat 1)) (hψ : ψ ∈ SP 1)
    (θ : unitInterval → ℝ) (hθ : IsArgLift (fun t => rhoHat (ψ t)) θ) (k : ℤ) :
    (2 < (ψ 1).trace → |θ 1 - θ 0 - 2 * Real.pi * k| < Real.pi / 2 → czIndex ψ = 2 * k) ∧
    ((ψ 1).trace < 2 → 2 * Real.pi * k < θ 1 - θ 0 → θ 1 - θ 0 < 2 * Real.pi * k + 2 * Real.pi →
      czIndex ψ = 2 * k + 1) := by
  sorry

end ConleyZehnder
