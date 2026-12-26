import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Explicit form of the contact-plane projection `W(y) = J̃_{id}(y) - J̃_0(y)` (`id` and `0` the
constant fields). With `x = proj H y`, for every `y` and `v`:
`W(y) v = v - (dH(x) v / dH(x) x) x - λ₀(x)(v) R(x)`. -/
theorem jtilde_id_sub_jtilde_zero_apply {n : ℕ} (H : V n → ℝ) (y v : V n) :
    (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) v =
      v - (fderiv ℝ H (proj H y) v / fderiv ℝ H (proj H y) (proj H y)) • proj H y -
        liouville (proj H y) v • reeb H (proj H y) := by
  sorry

end FiniteEnergyPlane
