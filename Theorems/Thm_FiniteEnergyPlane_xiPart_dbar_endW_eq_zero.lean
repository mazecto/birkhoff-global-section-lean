import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric

/-- Let `u` be a finite-energy `J̃`-holomorphic curve on `D \ {0}` and `w = proj ∘ u` in the
cylindrical coordinates `cylEnd` at `0`. With `π_w v = v - (dH(w) v / dH(w) w) w - λ₀(w)(v) R(w)`,
the projection onto `ξ_w` along `w` and the Reeb vector, `π_w ∂ₛw + J(w) π_w ∂ₜw = 0` for `s > 0`. -/
theorem xiPart_dbar_endW_eq_zero {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    let w := endW H u cylEnd (s, t)
    let πw : V n → V n := fun v =>
      v - (fderiv ℝ H w v / fderiv ℝ H w w) • w - liouville w v • reeb H w
    πw (fderiv ℝ (endW H u cylEnd) (s, t) (1, 0)) +
      J w (πw (fderiv ℝ (endW H u cylEnd) (s, t) (0, 1))) = 0 := by
  sorry

end FiniteEnergyPlane
