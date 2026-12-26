import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- For every symplectic matrix `A` there is an angle `θ` such that `A · e^{θ J₀}`, with
`e^{θ J₀} = cos θ · Id + sin θ · J₀`, does not have `1` as an eigenvalue. -/
theorem exists_rotation_mul_mem_spStar {n : ℕ} (A : Mat n) (hA : IsSymplectic A) :
    ∃ θ : ℝ, A * (Real.cos θ • (1 : Mat n) + Real.sin θ • J₀ n) ∈ SpStar n := by sorry

end ConleyZehnder
