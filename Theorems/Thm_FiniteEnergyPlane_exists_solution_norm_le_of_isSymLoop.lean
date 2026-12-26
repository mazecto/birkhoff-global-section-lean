import Definitions.Def_CauchyRiemannIndex_Setting

namespace FiniteEnergyPlane

/-- Solutions of `ζ' = J₀ S(t) ζ` for a loop `S` of symmetric `2 × 2` matrices (continuous and
`1`-periodic). Every initial value `ζ(t₀) = a₀` has a solution on `ℝ`, and for each `Λ ≥ 0` there
is `C ≥ 1` such that every solution satisfies `‖ζ(t₀ + s)‖ ≤ C ‖ζ(t₀)‖` and
`‖ζ(t₀)‖ ≤ C ‖ζ(t₀ + s)‖` whenever `|s| ≤ Λ`. -/
theorem exists_solution_norm_le_of_isSymLoop (S : ℝ → CauchyRiemannIndex.Mat 1)
    (hS : CauchyRiemannIndex.IsSymLoop S) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ (t₀ : ℝ) (a₀ : CauchyRiemannIndex.Vec 1), ∃ ζ : ℝ → CauchyRiemannIndex.Vec 1,
        (∀ t, HasDerivAt ζ (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * S t) (ζ t)) t) ∧
        ζ t₀ = a₀) ∧
      ∀ ζ : ℝ → CauchyRiemannIndex.Vec 1,
        (∀ t, HasDerivAt ζ (Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ 1 * S t) (ζ t)) t) →
        ∀ t₀ s : ℝ, |s| ≤ Λ → ‖ζ (t₀ + s)‖ ≤ C * ‖ζ t₀‖ ∧ ‖ζ t₀‖ ≤ C * ‖ζ (t₀ + s)‖ := by
  sorry

end FiniteEnergyPlane
