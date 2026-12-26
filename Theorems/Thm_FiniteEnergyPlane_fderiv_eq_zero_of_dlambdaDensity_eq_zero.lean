import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- Let `u` be `J̃`-holomorphic at `z` (differentiable at `z`, `u z ≠ 0`, `∂̄_{J̃} u (z) = 0`), and
write `u = (a, w)`. If `z` is a critical point of `a = aCoord ∘ u` and the `dλ`-density
`ω₀(∂ₛw, ∂ₜw)` vanishes at `z`, then `Du(z) = 0`. -/
theorem fderiv_eq_zero_of_dlambdaDensity_eq_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0)
    (ha : fderiv ℝ (fun z => aCoord H (u z)) z = 0) (hd : dlambdaDensity H u z = 0) :
    fderiv ℝ u z = 0 := by
  sorry

end FiniteEnergyPlane
