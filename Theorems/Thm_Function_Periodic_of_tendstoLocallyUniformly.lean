import Mathlib

open Filter Topology Set
open scoped ContDiff NNReal

namespace Function.Periodic

/-- A continuous locally uniform limit of `T k`-periodic functions with `0 < T k → T₀` is `T₀`-periodic, and
it is constant if `T₀ = 0`. -/
theorem of_tendstoLocallyUniformly {E : Type*} [MetricSpace E]
    {x : ℕ → ℝ → E} {y : ℝ → E} {T : ℕ → ℝ} {T₀ : ℝ} (hx : TendstoLocallyUniformly x y atTop)
    (hy : Continuous y) (hT : Tendsto T atTop (𝓝 T₀)) (hTpos : ∀ k, 0 < T k)
    (hper : ∀ k, Function.Periodic (x k) (T k)) :
    Function.Periodic y T₀ ∧ (T₀ = 0 → ∀ t, y t = y 0) := by sorry

end Function.Periodic
