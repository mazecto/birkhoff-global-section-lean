import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric

/-- Finite energy of the radial lift of a disk with rotationally symmetric Liouville pullback. Let
`w` be `C¹` on the disk of radius `R > 1` with values in `S`, and suppose
`w*λ = K (s dt - t ds)` there, `K > 0`. Then the lift `z ↦ e^{K(|z|² - 1)} w(z)` has finite
Hofer energy on the open unit disk. -/
theorem energy_exp_smul_lt_top_of_liouville_eq {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ) (hR : 1 < R) (hK : 0 < K)
    (hw : ContDiffOn ℝ 1 w (ball 0 R)) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re) :
    energy H (ball 0 1) (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) < ⊤ := by
  sorry

end FiniteEnergyPlane
