import Definitions.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Let `1 < p < ∞`, `r < R`, and let `f ∈ L^p(B(c, R); E)`. If for `v = 1` and `v = i` the difference
quotients `h⁻¹ (f(· + h v) - f)` are bounded in `L^p(B(c, r))` uniformly in real `h` with
`0 < |h| < δ`, then `f` has weak partial derivatives on `B(c, r)`, and both lie in `L^p(B(c, r))`. -/
theorem exists_hasWeakPartialsOn_of_diffQuot_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) {c : ℂ} {r R : ℝ}
    (hrR : r < R) {f : ℂ → E} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball c R)))
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ)
    (hC : ∀ v ∈ ({1, Complex.I} : Set ℂ), ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (fun z => h⁻¹ • (f (z + (h : ℂ) * v) - f z)) (ENNReal.ofReal p)
        (volume.restrict (ball c r)) ≤ ENNReal.ofReal C) :
    ∃ fs ft : ℂ → E, HasWeakPartialsOn (ball c r) f fs ft ∧
      MemLp fs (ENNReal.ofReal p) (volume.restrict (ball c r)) ∧
      MemLp ft (ENNReal.ofReal p) (volume.restrict (ball c r)) := by
  sorry

end JHolomorphic
