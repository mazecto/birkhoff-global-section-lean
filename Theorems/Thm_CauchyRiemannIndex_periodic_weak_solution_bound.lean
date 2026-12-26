import Definitions.Def_CauchyRiemannIndex_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

namespace CauchyRiemannIndex

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

/-- Let `S∞` be a nondegenerate loop of symmetric matrices. There is a constant `C` with the
following property. If `η, f : ℝ → ℝ²ⁿ` are integrable on `[0, 1)` and `η` is a weak periodic
solution of `J₀ η' + S∞(t) η = f`, meaning that
`∫₀¹ ⟨J₀ ψ' + S∞ ψ, η⟩ dt = ∫₀¹ ⟨ψ, f⟩ dt` for every smooth `1`-periodic `ψ : ℝ → ℝ²ⁿ`, then
`|η(t)| ≤ C ∫₀¹ |f|` for almost every `t ∈ [0, 1)`.

This is an `L¹ → L^∞` bound for the periodic problem of the asymptotic operator
`-J₀ ∂ₜ - S∞`, used for slices `t ↦ u(s, t)` of sections of the cylinder. -/
theorem periodic_weak_solution_bound (n : ℕ) (Sinf : ℝ → Mat n) (hS : IsSymLoop Sinf)
    (hnd : IsNondegenerate Sinf) :
    ∃ C : ℝ, ∀ η f : ℝ → Vec n, IntegrableOn η (Set.Ico 0 1) → IntegrableOn f (Set.Ico 0 1) →
      (∀ ψ : ℝ → Vec n, ContDiff ℝ ∞ ψ → Function.Periodic ψ 1 →
        ∫ t in Set.Ico (0 : ℝ) 1, inner ℝ (Matrix.toEuclideanLin (J₀ n) (deriv ψ t) +
          Matrix.toEuclideanLin (Sinf t) (ψ t)) (η t) =
        ∫ t in Set.Ico (0 : ℝ) 1, inner ℝ (ψ t) (f t)) →
      ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ‖η t‖ ≤ C * ∫ t in Set.Ico (0 : ℝ) 1, ‖f t‖ := by
  sorry

end CauchyRiemannIndex
