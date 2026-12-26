import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- Gutt, Proposition 8 (4), Product: `μ_CZ(ψ' ⋄ ψ'') = μ_CZ(ψ') + μ_CZ(ψ'')` for
`ψ' ∈ SP(n')`, `ψ'' ∈ SP(n'')`. -/
theorem czIndex_product {n' n'' : ℕ} (ψ₁ : C(unitInterval, Mat n')) (hψ₁ : ψ₁ ∈ SP n')
    (ψ₂ : C(unitInterval, Mat n'')) (hψ₂ : ψ₂ ∈ SP n'')
    (ψ : C(unitInterval, Mat (n' + n''))) (hψ : ∀ t, ψ t = diamond (ψ₁ t) (ψ₂ t)) :
    czIndex ψ = czIndex ψ₁ + czIndex ψ₂ := by sorry

end ConleyZehnder
