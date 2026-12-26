import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Filter Topology

/-- The Cauchy–Riemann equations of `J̃` in the coordinates `(a, w)`, at a single point, read
backwards. Let `w : ℂ → V n` take values in `S` near `z`, let `a : ℂ → ℝ`, both differentiable at
`z`, and suppose `∂ₛa = λ_w(∂ₜw)`, `∂ₜa = -λ_w(∂ₛw)` and `J(w) π_ξ ∂ₛw = π_ξ ∂ₜw` at `z`. Then
`u = e^{2a} w` satisfies `∂̄_{J̃} u (z) = 0`. -/
theorem dbarJ_exp_smul_eq_zero_of_liouville {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (a : ℂ → ℝ) (w : ℂ → V n) (z : ℂ)
    (ha : DifferentiableAt ℝ a z) (hw : DifferentiableAt ℝ w z)
    (hwS : ∀ᶠ z' in 𝓝 z, w z' ∈ energySurface H)
    (hs : ds a z = liouville (w z) (dt w z)) (ht : dt a z = -liouville (w z) (ds w z))
    (hJw : J (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z)) :
    JHolomorphic.dbarJ (Jtilde H J) (fun z => Real.exp (2 * a z) • w z) z = 0 := by
  sorry

end FiniteEnergyPlane
