import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Let `p > 1`, `U ⊆ ℂ` open and `A` a smooth family of real-linear maps of `ℂ` on `U`. If `u : ℂ → ℂ` lies in
`L^p(K)` for every compact `K ⊆ U` and solves `∂ₛu + i ∂ₜu + A u = 0` on `U` in the sense of distributions, then `u`
agrees almost everywhere on `U` with a smooth solution of this equation. -/
theorem exists_contDiffOn_ae_eq_of_weak_dbar_add_clm_eq_zero (p : ℝ) (hp : 1 < p) (U : Set ℂ)
    (hU : IsOpen U) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A U) (u : ℂ → ℂ)
    (hu : ∀ K ⊆ U, IsCompact K → MemLp u (ENNReal.ofReal p) (volume.restrict K))
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, (fderiv ℝ φ z 1 • u z + fderiv ℝ φ z Complex.I • (Complex.I * u z)) =
        ∫ z, φ z • A z (u z)) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ (∀ᵐ z ∂(volume.restrict U), u z = f z) ∧
      ∀ z ∈ U, fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I + A z (f z) = 0 := by
  sorry

end JHolomorphic
