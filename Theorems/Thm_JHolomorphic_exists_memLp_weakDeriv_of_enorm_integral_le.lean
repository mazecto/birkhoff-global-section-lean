import Definitions.Def_JHolomorphic_Setting
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- Let `1 < p < ∞`, `q = p / (p - 1)`, `U ⊆ ℂ` open, `f : ℂ → E` integrable on compact subsets of
`U`, and `v ∈ ℂ`. If `‖∫ (Dφ · v) f‖ ≤ C ‖φ‖_{L^q(U)}` for every real `C^∞` function `φ` with compact
support in `U`, then `f` has a weak derivative `g` in the direction `v` on `U`, i.e.
`∫ (Dφ · v) f = -∫ φ g` for all such `φ`, and `g ∈ L^p(U)`. -/
theorem exists_memLp_weakDeriv_of_enorm_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → E} (hf : ∀ K ⊆ U, IsCompact K → IntegrableOn f K) (v : ℂ) (C : ℝ)
    (hC : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ‖∫ z, fderiv ℝ φ z v • f z‖ₑ ≤
        ENNReal.ofReal C * eLpNorm φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict U)) :
    ∃ g : ℂ → E, MemLp g (ENNReal.ofReal p) (volume.restrict U) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, fderiv ℝ φ z v • f z = -∫ z, φ z • g z := by
  sorry

end JHolomorphic
