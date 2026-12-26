import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

/-- Two `C²` disks `e, e' : ℂ → V 1` whose characteristic fields differ by the rotated gradient
`(∂ₜh, -∂ₛh)` of a `C²` function `h` have the same `ω₀`-area density `ω₀(∂ₛe, ∂ₜe)` at every
point. -/
theorem omega0_ds_dt_eq_of_charField_eq_add (e e' : ℂ → V 1) (h : ℂ → ℝ)
    (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e') (hh : ContDiff ℝ 2 h)
    (hc : ∀ z, charField e' z = charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) (z : ℂ) :
    omega0 (ds e' z) (dt e' z) = omega0 (ds e z) (dt e z) := by
  sorry

end FiniteEnergyPlane
