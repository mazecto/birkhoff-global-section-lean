import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- The projection `π v = v - λ₀(v) R` along the Reeb field on tangent vectors of `S`. Let
`S = H⁻¹(1)` be a strictly star-shaped level in `V 1 = ℝ⁴`, `x ∈ S`, and `u, v ∈ ker dH(x)`. Then
`π u` lies in `ξ_x = ker λ₀(x) ∩ ker dH(x)`, and `ω₀(π u, π v) = ω₀(u, v)`. -/
theorem isInXi_piXi_and_omega0_piXi (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V 1) (hx : x ∈ energySurface H) (u v : V 1) (hu : fderiv ℝ H x u = 0)
    (hv : fderiv ℝ H x v = 0) :
    IsInXi H x (piXi H x u) ∧ omega0 (piXi H x u) (piXi H x v) = omega0 u v := by
  sorry

end FiniteEnergyPlane
