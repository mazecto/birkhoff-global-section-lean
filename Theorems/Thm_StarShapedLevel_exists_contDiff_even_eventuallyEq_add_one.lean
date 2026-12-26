import Mathlib

open Set Filter Topology
open scoped ContDiff

namespace StarShapedLevel

/-- An even global defining function for a symmetric star-shaped hypersurface. Let `S = -S` be a compact
set in a finite-dimensional real normed space, `0 ∉ S`, met exactly once by every ray from the origin.
Let `F` be an even function, smooth on an open set `U ⊇ S`, with `F = 0` and `dF(x) x > 0` on `S`. Then
there is a smooth even function `H` on the whole space whose level `{H = 1}` is exactly `S` and which
agrees with `F + 1` near every point of `S`. -/
theorem exists_contDiff_even_eventuallyEq_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → ℝ) (U S : Set E) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hSU : S ⊆ U) (hS : IsCompact S) (h0 : (0 : E) ∉ S)
    (hray : ∀ u : E, u ≠ 0 → ∃! r : ℝ, 0 < r ∧ r • u ∈ S)
    (hF0 : ∀ x ∈ S, F x = 0) (htr : ∀ x ∈ S, 0 < fderiv ℝ F x x)
    (hFe : ∀ x, F (-x) = F x) (hSe : ∀ x ∈ S, -x ∈ S) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, H (-x) = H x) ∧ (∀ x, H x = 1 ↔ x ∈ S) ∧
      ∀ x ∈ S, H =ᶠ[𝓝 x] fun y => F y + 1 := by sorry

end StarShapedLevel
