import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt, Proposition 8 (7), Determinant:
`(-1)^{n - μ_CZ(ψ)} = sign det(Id - ψ(1))`. -/
theorem czIndex_determinant {n : ℕ} (ψ : C(unitInterval, Mat n)) (hψ : ψ ∈ SP n) :
    (-1 : ℝ) ^ ((n : ℤ) - czIndex ψ) = Real.sign (1 - ψ 1).det := by sorry

end ConleyZehnder
