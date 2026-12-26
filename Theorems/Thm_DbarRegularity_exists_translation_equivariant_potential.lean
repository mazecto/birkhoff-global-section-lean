import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace DbarRegularity

open MeasureTheory Metric
open scoped BoundedContinuousFunction ENNReal ContDiff

/-- **A translation-equivariant local right inverse of `∂ₛ + i ∂ₜ` on `L⁴(ℂ; ℂⁿ)`.** There are bounded
real-linear operators `A : L⁴(ℂ; ℂⁿ) → C_b(ℂ; ℂⁿ)` and `T : L⁴(ℂ; ℂⁿ) → L⁴(ℂ; ℂⁿ)` which commute with
translations, such that `T g` is the weak `t`-derivative of `A g` on `ℂ` for every `g` and such that
`∂ₛ(A g) + i ∂ₜ(A g) = g` weakly on the unit disc whenever `g` vanishes almost everywhere outside the
disc of radius `3`. The weak identities are tested against real `C^∞` functions of compact support. -/
theorem exists_translation_equivariant_potential (n : ℕ) [Fact ((1 : ℝ≥0∞) ≤ 4)] :
    ∃ (A : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ) →L[ℝ]
          (ℂ →ᵇ EuclideanSpace ℂ (Fin n)))
      (T : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ) →L[ℝ]
          Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)),
      (∀ (a : ℂ) (g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)) (x : ℂ),
        A (Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g) x
          = A g (x + a)) ∧
      (∀ (a : ℂ) (g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ)),
        T (Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a) g)
          = Lp.compMeasurePreserving (fun x : ℂ => x + a) (measurePreserving_add_right volume a)
              (T g)) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ),
          ∫ x, fderiv ℝ φ x Complex.I • A g x = -∫ x, φ x • T g x) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 1 →
        ∀ g : Lp (EuclideanSpace ℂ (Fin n)) 4 (volume : Measure ℂ),
          (∀ᵐ x : ℂ, 3 ≤ ‖x‖ → g x = 0) →
          (∫ x, fderiv ℝ φ x 1 • A g x) + Complex.I • ∫ x, fderiv ℝ φ x Complex.I • A g x
            = -∫ x, φ x • g x := by
  sorry

end DbarRegularity
