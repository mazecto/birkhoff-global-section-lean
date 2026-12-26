import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

namespace JHolomorphic

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

/-- Let `1 < p < ∞`, `r < R`, `f` integrable on `B(c, R)`, and `v` a unit vector. If the difference
quotients `h⁻¹ (f(· + h v) - f)` have `L^p(B(c, r))` norm at most `C` for all real `h` with
`0 < |h| < δ`, then for every real `C^∞` function `φ` with compact support in `B(c, r)`,
`‖∫ (Dφ · v) f‖ ≤ C ‖φ‖_{L^q(B(c, r))}`, where `q = p / (p - 1)`. -/
theorem enorm_integral_fderiv_smul_le_of_diffQuot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : ℝ) (hp : 1 < p) {c : ℂ} {r R : ℝ} (hrR : r < R) {f : ℂ → E}
    (hf : IntegrableOn f (ball c R)) (v : ℂ) (hv : ‖v‖ = 1) (δ : ℝ) (hδ : 0 < δ) (C : ℝ)
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (f (z + (h : ℂ) * v) - f z)) (ENNReal.ofReal p)
        (volume.restrict (ball c r)) ≤ ENNReal.ofReal C)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ ball c r) :
    ‖∫ z, fderiv ℝ φ z v • f z‖ₑ ≤
      ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (ball c r)) := by
  sorry

end JHolomorphic
