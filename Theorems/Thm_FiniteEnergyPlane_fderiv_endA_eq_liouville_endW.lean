import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- The Cauchy–Riemann equations of a `J̃`-holomorphic curve in the coordinates `(a, w)` along
the cylindrical end at the puncture `0`. Let `u` be `J̃`-holomorphic on `D \ {0}` and nonvanishing
there. For `s > 0`, the coordinates `a = endA` and `w = endW` in the cylindrical coordinates
`cylEnd` are differentiable at `(s, t)` and satisfy `∂ₛa = λ_w(∂ₜw)` and `∂ₜa = -λ_w(∂ₛw)`,
where `λ_w(v) = ½ ω₀(w, v)` is the Liouville form. -/
theorem fderiv_endA_eq_liouville_endW {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ {0}) u)
    (hu0 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, u z ≠ 0) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    DifferentiableAt ℝ (endA H u cylEnd) (s, t) ∧ DifferentiableAt ℝ (endW H u cylEnd) (s, t) ∧
      fderiv ℝ (endA H u cylEnd) (s, t) (1, 0) =
        liouville (endW H u cylEnd (s, t)) (fderiv ℝ (endW H u cylEnd) (s, t) (0, 1)) ∧
      fderiv ℝ (endA H u cylEnd) (s, t) (0, 1) =
        -liouville (endW H u cylEnd (s, t)) (fderiv ℝ (endW H u cylEnd) (s, t) (1, 0)) := by
  sorry

end FiniteEnergyPlane
