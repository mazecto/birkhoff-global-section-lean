import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Removing the zeros of a one-form by a small exact form. Let `β` be a continuous one-form on a finite-dimensional real normed
space, `K` compact, `N ⊇ K` open, and suppose `β` has no zeros in `N \ K`. Let `F` be a `C¹` function with `F = 0` and `dF ≠ 0` on `K`, such
that near each point of `K` and off `K` the form `β + c dF` is nonzero for every `c ≥ 0`. Then for every `δ > 0` there is a smooth function
`h` with compact support in `N` and `|h| < δ` such that `β + dh` has no zeros in `N`. -/
theorem exists_add_fderiv_ne_zero_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : E → E →L[ℝ] ℝ) (hβ : Continuous β) (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (K N : Set E) (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N) (hFK : ∀ k ∈ K, F k = 0)
    (hdF : ∀ k ∈ K, fderiv ℝ F k ≠ 0) (hN0 : ∀ p ∈ N, p ∉ K → β p ≠ 0)
    (hno : ∀ k ∈ K, ∀ᶠ p in 𝓝 k, p ∉ K → ∀ c : ℝ, 0 ≤ c → β p + c • fderiv ℝ F p ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
      ∀ p ∈ N, β p + fderiv ℝ h p ≠ 0 := by
  sorry

end FiniteEnergyPlane
