import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric

/-- Energy density of the radial lift of a map into `S` with rotationally symmetric Liouville
pullback. Let `w` take values in `S` on the disk of radius `R`, with
`w*λ = K (s dt - t ds)` there. Then at every point `z` of that disk, for every `φ`, the energy
density of `u(z) = e^{K(|z|² - 1)} w(z)` is
`φ'(K(|z|² - 1)/2) K² |z|² + φ(K(|z|² - 1)/2) ω₀(∂ₛw, ∂ₜw)`. -/
theorem energyDensity_exp_smul_eq_of_liouville_eq {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ)
    (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re)
    (φ : ℝ → ℝ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
    energyDensity H φ (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) z =
      deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2) +
        φ (K * (‖z‖ ^ 2 - 1) / 2) * omega0 (ds w z) (dt w z) := by
  sorry

end FiniteEnergyPlane
