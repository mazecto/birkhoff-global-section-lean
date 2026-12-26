import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The Cauchy–Riemann equations of a `J̃`-holomorphic map in the coordinates `(a, w)`, at a
single point. Let `u` be differentiable at `z` with `u z ≠ 0` and `∂̄_{J̃} u (z) = 0`, and write
`a = aCoord ∘ u`, `w = proj ∘ u`. Then `∂ₛa = λ_w(∂ₜw)` and `∂ₜa = -λ_w(∂ₛw)` at `z`, where
`λ_w(v) = ½ ω₀(w, v)` is the Liouville form. -/
theorem ds_aCoord_eq_liouville_dt_proj {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
      dt (fun z => aCoord H (u z)) z =
        -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) := by
  sorry

end FiniteEnergyPlane
