import Definitions.Def_ConleyZehnder_Setting

namespace ConleyZehnder

/-- `μ_CZ` is constant along a continuous one-parameter family `s ↦ H (s, ·)` of paths in
`SP(n)`: if every `H (s, t)` is symplectic, `H (s, 0) = Id` and `1` is not an eigenvalue of
`H (s, 1)`, then the paths `H (0, ·)` and `H (1, ·)` have the same Conley–Zehnder index. -/
theorem czIndex_eq_of_family {n : ℕ} (H : C(unitInterval × unitInterval, Mat n))
    (hH : ∀ s t, IsSymplectic (H (s, t))) (h0 : ∀ s, H (s, 0) = 1)
    (h1 : ∀ s, (1 - H (s, 1)).det ≠ 0)
    (ψ₀ ψ₁ : C(unitInterval, Mat n)) (hψ₀ : ∀ t, ψ₀ t = H (0, t))
    (hψ₁ : ∀ t, ψ₁ t = H (1, t)) :
    czIndex ψ₁ = czIndex ψ₀ := by sorry

end ConleyZehnder
