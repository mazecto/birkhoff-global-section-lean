import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Let `V : ℂ → ℂ` be `C¹` with `V z₀ = 0` and `det DV(z₀) > 0`, and let `p, q : ℂ → ℂ` be continuous
on a ball about `z₀` with `Im(conj (p z₀) · q z₀) > 0`. Then for every small radius `ρ > 0` the loop
`t ↦ Re V(z) · p z + Im V(z) · q z`, `z = z₀ + ρ e^{2πit}`, has winding number `1`. -/
theorem exists_hasLoopWind_re_mul_add_im_mul_of_det_pos (V p q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ)
    (hR : 0 < R) (hV : ContDiff ℝ 1 V) (hV0 : V z₀ = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ))
    (hp : ContinuousOn p (ball z₀ R)) (hq : ContinuousOn q (ball z₀ R))
    (hpq : 0 < (starRingEnd ℂ (p z₀) * q z₀).im) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t =>
      ((V (z₀ + ccwLoop ρ t)).re : ℂ) * p (z₀ + ccwLoop ρ t) +
        ((V (z₀ + ccwLoop ρ t)).im : ℂ) * q (z₀ + ccwLoop ρ t)) 1 := by
  sorry

end FiniteEnergyPlane
