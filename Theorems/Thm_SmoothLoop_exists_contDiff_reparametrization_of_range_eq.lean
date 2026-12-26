import Mathlib

open Set Filter Topology
open scoped ContDiff

namespace SmoothLoop

/-- Two smooth regular `1`-periodic parametrizations of the same embedded closed curve in a
finite-dimensional real normed space differ by a diffeomorphism of the circle: `β = α ∘ h` with `h`
smooth, `h' ≠ 0` and `h (s + 1) = h s ± 1`. -/
theorem exists_contDiff_reparametrization_of_range_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (α β : ℝ → E) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hαp : ∀ s, α (s + 1) = α s) (hβp : ∀ s, β (s + 1) = β s)
    (hαi : ∀ s t, α s = α t → ∃ n : ℤ, s = t + n) (hβi : ∀ s t, β s = β t → ∃ n : ℤ, s = t + n)
    (hα' : ∀ s, deriv α s ≠ 0) (hβ' : ∀ s, deriv β s ≠ 0) (hr : range β = range α) :
    ∃ (h : ℝ → ℝ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ContDiff ℝ ∞ h ∧ (∀ s, h (s + 1) = h s + ε) ∧
      (∀ s, deriv h s ≠ 0) ∧ ∀ s, β s = α (h s) := by sorry

end SmoothLoop
