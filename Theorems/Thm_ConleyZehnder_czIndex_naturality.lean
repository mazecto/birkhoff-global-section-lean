import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt, Proposition 8 (1), Naturality: `μ_CZ(φψφ⁻¹) = μ_CZ(ψ)` for every path `φ`
of symplectic matrices. -/
theorem czIndex_naturality {n : ℕ} (φ : C(unitInterval, Mat n))
    (hφ : ∀ t, IsSymplectic (φ t)) (ψ : C(unitInterval, Mat n)) (hψ : ψ ∈ SP n)
    (ψ' : C(unitInterval, Mat n)) (hψ' : ∀ t, ψ' t = φ t * ψ t * (φ t)⁻¹) :
    czIndex ψ' = czIndex ψ := by sorry

end ConleyZehnder
