import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace DbarRegularity

open MeasureTheory Metric
open scoped ENNReal NNReal

/-- `W^{1,p}` bound for the second-order remainder of a superposition operator on the unit disk
`D = ball 0 1`. Let `1 ≤ p < ∞`, `ρ, M ∈ ℝ`, and let `Ω = D × B_X(0, ρ)`. There is `C` such that: if
`f` is `C³` on `Ω` with all derivatives of order `≤ 3` bounded by `M` on `Ω`, and `f₀` is `C²` on `Ω` with
the derivatives of `f - f₀` of order `≤ 2` bounded by `ε` on `Ω`, then for maps `a, b : ℂ → X` that are
`C¹` on `D`, with `‖a‖ ≤ α`, `‖b‖ ≤ β` on `D` and `α + β < ρ`, the map
`N z = f (z, a z + b z) - f (z, a z) - D_x f₀ (z, 0) (b z)` satisfies
`‖N‖_{W^{1,p}(D)} ≤ C (ε + α + β) (β + ‖Db‖_{L^p(D)}) + C β ‖Da‖_{L^p(D)}`. -/
theorem sobolevNorm_one_superposition_remainder_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hp' : p < ⊤) (ρ M : ℝ) :
    ∃ C : ℝ≥0, ∀ (f f₀ : ℂ × X → Y) (ε : ℝ),
      ContDiffOn ℝ 3 f (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      ContDiffOn ℝ 2 f₀ (ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M) →
      (∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
        ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε) →
      ∀ (a b : ℂ → X) (α β : ℝ≥0∞), ContDiffOn ℝ 1 a (ball 0 1) → ContDiffOn ℝ 1 b (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖a z‖ ≤ α) →
        (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖b z‖ ≤ β) → α + β < ENNReal.ofReal ρ →
        sobolevNorm 1 p (ball 0 1)
            (fun z => f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)) ≤
          C * (ENNReal.ofReal ε + α + β) *
              (β + eLpNorm (fun z => fderiv ℝ b z) p (volume.restrict (ball 0 1))) +
            C * β * eLpNorm (fun z => fderiv ℝ a z) p (volume.restrict (ball 0 1)) := by
  sorry

end DbarRegularity
