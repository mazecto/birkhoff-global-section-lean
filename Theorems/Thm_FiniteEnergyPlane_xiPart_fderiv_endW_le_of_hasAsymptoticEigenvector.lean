import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Exponential decay of the contact component of the derivative along an end with an asymptotic eigenvector. Let `u` have an
asymptotic eigenvalue `μ` along the end `e`, with sign `ε`, and let `w(s, t) = proj (u (e s t))`. The projection of `Dw(s, t) a` to
the contact plane at `w(s, t)` along the radial and the Reeb direction is `(J̃_{id} - J̃_0)(w(s, t)) (Dw(s, t) a)` (`id` and `0` the
constant fields); for large `s` it is at most `C e^{εμs} ‖a‖`, uniformly in `t`. -/
theorem xiPart_fderiv_endW_le_of_hasAsymptoticEigenvector (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (u : ℂ → V 1) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u e P ε μ v) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ (t : ℝ) (a : ℝ × ℝ),
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (endW H u e (s, t)) -
          Jtilde H (fun _ => 0) (endW H u e (s, t))) (fderiv ℝ (endW H u e) (s, t) a)‖ ≤
        C * Real.exp (ε * μ * s) * ‖a‖ := by
  sorry

end FiniteEnergyPlane
