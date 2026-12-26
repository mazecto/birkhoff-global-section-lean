import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `S∞ : ℝ → ℝ^{2n×2n}` be continuous with symmetric values, and let `u` be a test
section of the cylinder `ℝ × S¹`. Then
`∫ |∂ₛu + J₀ ∂ₜu + S∞(t) u|² = ∫ |∂ₛu|² + ∫ |J₀ ∂ₜu + S∞(t) u|²`
over `ℝ × [0, 1)`.

So the `L²` norm of the translation-invariant Cauchy–Riemann operator `D = ∂ₛ + J₀ ∂ₜ + S∞(t)`
splits into the `s`-derivative part and the asymptotic operator part. -/
theorem crOp_energy_identity (n : ℕ) (Sinf : ℝ → Mat n) (hc : Continuous Sinf)
    (hsymm : ∀ t, (Sinf t).IsSymm) (u : ℝ × ℝ → Vec n) (hu : IsTestSection u) :
    ∫ x, ‖crOp (fun x : ℝ × ℝ => Sinf x.2) u x‖ ^ 2 ∂cylMeasure =
      ∫ x, ‖partialS u x‖ ^ 2 ∂cylMeasure +
        ∫ x, ‖Matrix.toEuclideanLin (J₀ n) (partialT u x) +
          Matrix.toEuclideanLin (Sinf x.2) (u x)‖ ^ 2 ∂cylMeasure := by
  sorry

end CauchyRiemannIndex
