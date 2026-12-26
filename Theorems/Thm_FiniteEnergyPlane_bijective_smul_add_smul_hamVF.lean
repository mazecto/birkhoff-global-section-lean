import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- A basis of `ℝ⁴` adapted to a strictly star-shaped level. Let `x ∈ S` and let `u, v ∈ ker dH(x)`
with `ω₀(u, v) ≠ 0`. Then `u`, `v`, the Hamiltonian vector `X_H(x)` and the position vector `x`
form a basis of `V 1`: the linear map `(p, c) ↦ (Re p) u + (Im p) v + (Re c) X_H(x) + (Im c) x` from
`ℂ × ℂ` is bijective. -/
theorem bijective_smul_add_smul_hamVF (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V 1) (hx : x ∈ energySurface H) (u v : V 1) (hu : fderiv ℝ H x u = 0)
    (hv : fderiv ℝ H x v = 0) (huv : omega0 u v ≠ 0) :
    Function.Bijective
      (fun p : ℂ × ℂ => p.1.re • u + p.1.im • v + p.2.re • hamVF H x + p.2.im • x) := by
  sorry

end FiniteEnergyPlane
