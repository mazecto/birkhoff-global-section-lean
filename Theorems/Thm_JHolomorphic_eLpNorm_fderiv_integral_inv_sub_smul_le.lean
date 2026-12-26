import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

namespace JHolomorphic

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Let `E` be a finite-dimensional complex normed space, `2 < p < ∞` and `R > 0`. There is
`M ≥ 0` such that for every smooth `h : ℂ → E` with compact support in the disc `B_{2R}(0)`, the
map `w(z) = ∫ (z - ζ)⁻¹ h(ζ) dζ` satisfies `‖∂ₛw‖_{L^p(B_R)} + ‖∂ₜw‖_{L^p(B_R)} ≤ M ‖h‖_{L^p}`. -/
theorem eLpNorm_fderiv_integral_inv_sub_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (p R : ℝ) (hp : 2 < p) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℂ → E, ContDiff ℝ ∞ h → HasCompactSupport h →
      Function.support h ⊆ ball 0 (2 * R) →
      eLpNorm (fun z => fderiv ℝ (fun z => ∫ ζ, (z - ζ)⁻¹ • h ζ) z 1) (ENNReal.ofReal p)
          (volume.restrict (ball 0 R)) +
        eLpNorm (fun z => fderiv ℝ (fun z => ∫ ζ, (z - ζ)⁻¹ • h ζ) z Complex.I) (ENNReal.ofReal p)
          (volume.restrict (ball 0 R)) ≤
        ENNReal.ofReal M * eLpNorm h (ENNReal.ofReal p) volume := by
  sorry

end JHolomorphic
