import Mathlib

namespace FiniteEnergyPlane

/-- Let `De, Du, N : ℂ → F` be real-linear with `De` injective and `(a, b) ↦ Du a + N b` injective, let
`γ ≠ 0`, and suppose `Du (i γ)` and `N 1` lie in the range of `De`. If `Du a + N b` lies in the range of `De`,
then `a ∈ ℝ · iγ` and `b ∈ ℝ`. -/
theorem exists_real_smul_of_add_mem_range {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (De Du N : ℂ →L[ℝ] F) (hDe : Function.Injective De) (γ : ℂ) (hγ : γ ≠ 0)
    (hinj : ∀ a b : ℂ, Du a + N b = 0 → a = 0 ∧ b = 0)
    (hx : Du (Complex.I * γ) ∈ Set.range De) (hy : N 1 ∈ Set.range De)
    (a b : ℂ) (hab : Du a + N b ∈ Set.range De) :
    ∃ r s : ℝ, a = r • (Complex.I * γ) ∧ b = s • (1 : ℂ) := by
  sorry

end FiniteEnergyPlane
