import Theorems.Thm_HunterPDE_Harmonic_sphereAverage_continuousOn
import Theorems.Thm_HunterPDE_Harmonic_hasDerivAt_sphereAverage_radial
import Theorems.Thm_HunterPDE_Harmonic_sphereAverage_radial_eq_ball_laplacian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set HunterPDE.Harmonic
set_option autoImplicit false

theorem HunterPDE.Harmonic.sphereAverage_mono_of_laplacian_nonneg {n : ℕ} (hn : 0 < n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hu : ∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 2 u y)
    (hΔ : ∀ y ∈ Metric.ball x r, 0 ≤ Laplacian.laplacian u y) :
    MonotoneOn (sphereAverage u x) (Icc 0 r) := by sorry
