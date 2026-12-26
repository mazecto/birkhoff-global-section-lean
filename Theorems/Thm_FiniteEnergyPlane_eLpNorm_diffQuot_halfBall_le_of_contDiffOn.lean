import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Horizontal difference quotients on an upper half-ball. Write `H = {Im z > 0}`. Let `q ≥ 1`,
`c : ℂ`, `ρ : ℝ` and a real `h ≠ 0`. If `u : ℂ → E` is of class `C¹` on `B(c, ρ + |h|) ∩ H`, then
the `L^q(B(c, ρ) ∩ H)` norm of `z ↦ h⁻¹ (u(z + h) - u(z))` is at most the
`L^q(B(c, ρ + |h|) ∩ H)` norm of the partial derivative `∂ₛu = Du(·) 1`. -/
theorem eLpNorm_diffQuot_halfBall_le_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (q : ℝ≥0∞) (hq : 1 ≤ q) (u : ℂ → E) (c : ℂ)
    (ρ h : ℝ) (hh : h ≠ 0)
    (hu : ContDiffOn ℝ 1 u (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) :
    eLpNorm (fun z => h⁻¹ • (u (z + h) - u z)) q
        (volume.restrict (ball c ρ ∩ {z : ℂ | 0 < z.im})) ≤
      eLpNorm (fun z => fderiv ℝ u z 1) q
        (volume.restrict (ball c (ρ + |h|) ∩ {z : ℂ | 0 < z.im})) := by
  sorry

end FiniteEnergyPlane
