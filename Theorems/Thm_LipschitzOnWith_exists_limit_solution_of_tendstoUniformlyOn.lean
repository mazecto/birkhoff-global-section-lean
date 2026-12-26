import Mathlib

open Filter Topology Set
open scoped ContDiff NNReal

namespace LipschitzOnWith

/-- Let `Xs k → X` uniformly on a closed set `S` on which `X` is Lipschitz, and let `x k : ℝ → E` be global
solutions of `x' = Xs k x` with values in `S` and `x k 0 → p`. Then `x k` converges locally uniformly on
`ℝ` to a global solution of `y' = X y` in `S` with `y 0 = p`. -/
theorem exists_limit_solution_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X : E → E} {Xs : ℕ → E → E} {S : Set E} {K : ℝ≥0}
    (hL : LipschitzOnWith K X S) (hS : IsClosed S) (hX : TendstoUniformlyOn Xs X atTop S)
    (x : ℕ → ℝ → E) (hx : ∀ k t, HasDerivAt (x k) (Xs k (x k t)) t) (hxS : ∀ k t, x k t ∈ S)
    (p : E) (h0 : Tendsto (fun k => x k 0) atTop (𝓝 p)) :
    ∃ y : ℝ → E, (∀ t, HasDerivAt y (X (y t)) t) ∧ (∀ t, y t ∈ S) ∧ y 0 = p ∧
      TendstoLocallyUniformly x y atTop := by sorry

end LipschitzOnWith
