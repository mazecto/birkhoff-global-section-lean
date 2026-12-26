import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Changing a one-form on the slice `s = 0` of `ℂ × ℝ` by an exact form. Let `α` be a smooth one-form on an open set `U` that contains `K × {0}`,
`K` compact, such that on `K × {0}` both `dα(∂ₓ, ∂_y)` and the coefficient of `α ∧ dα` are nonzero. There is `ε > 0` such that for every smooth
`h` with support in `K` and `|h| < ε` there is an injective immersion `Θ : ℂ → ℂ × ℝ`, equal to `z ↦ (z, 0)` near every point off `K`, that maps `K`
into `U` and satisfies `Θ*α = ι*α + dh` on `K`, where `ι z = (z, 0)`. -/
theorem exists_embedding_pullback_eq_add_fderiv (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0) ≠ 0)
    (hcont : ∀ z ∈ K,
      (fderiv ℝ α (z, 0) (Complex.I, 0) (0, 1) - fderiv ℝ α (z, 0) (0, 1) (Complex.I, 0)) * α (z, 0) (1, 0) +
      (fderiv ℝ α (z, 0) (0, 1) (1, 0) - fderiv ℝ α (z, 0) (1, 0) (0, 1)) * α (z, 0) (Complex.I, 0) +
      (fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0)) * α (z, 0) (0, 1) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v := by
  sorry

end FiniteEnergyPlane
