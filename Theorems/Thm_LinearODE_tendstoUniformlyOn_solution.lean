import Mathlib

open Filter Topology Set
open scoped ContDiff NNReal

namespace LinearODE

/-- If the coefficients `As k → A` uniformly on `[0, M]` and the initial values converge, then the solutions
of `x' = As k(t) x` converge uniformly on `[0, M]` to the solution of `x' = A(t) x`. -/
theorem tendstoUniformlyOn_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {As : ℕ → ℝ → E →L[ℝ] E} {M : ℝ} (hA : ContinuousOn A (Icc 0 M))
    (hAs : TendstoUniformlyOn As A atTop (Icc 0 M)) {x : ℝ → E} {xs : ℕ → ℝ → E}
    (hx : ∀ t ∈ Icc 0 M, HasDerivAt x (A t (x t)) t)
    (hxs : ∀ k, ∀ t ∈ Icc 0 M, HasDerivAt (xs k) (As k t (xs k t)) t)
    (h0 : Tendsto (fun k => xs k 0) atTop (𝓝 (x 0))) :
    TendstoUniformlyOn xs x atTop (Icc 0 M) := by sorry

end LinearODE
