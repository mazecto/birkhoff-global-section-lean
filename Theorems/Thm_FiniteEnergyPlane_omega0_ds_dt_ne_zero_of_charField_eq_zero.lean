import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric

/-- At a zero of its characteristic field, an embedded disk in a strictly star-shaped level has nonzero `dλ₀`-area density: if
`charField e z = 0` at a point `z` of the embedded disk `e`, then `ω₀(∂ₛe, ∂ₜe) ≠ 0` at `z`. -/
theorem omega0_ds_dt_ne_zero_of_charField_eq_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (h0 : charField e z = 0) : omega0 (ds e z) (dt e z) ≠ 0 := by
  sorry

end FiniteEnergyPlane
