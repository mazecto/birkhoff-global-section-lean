import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Bounds for `a ↦ f(p, a) - f(p, 0)`.** Let `S ⊆ Λ`, `B ⊆ E` be open convex with `0 ∈ B`,
and `f` a `C³` map on `S × B` whose derivatives of orders `1, 2, 3` are bounded by `K`. For
`p ∈ S`, `a ∈ B` and any `(dp, da)`:
(i) `‖f(p, a) - f(p, 0)‖ ≤ K ‖a‖`;
(ii) `‖Df(p, a)(dp, da) - Df(p, 0)(dp, 0)‖ ≤ K ‖a‖ ‖dp‖ + K ‖da‖`;
(iii) if also `p + dp ∈ S` and `a + da ∈ B`, the first-order remainder of
`(p, a) ↦ f(p, a) - f(p, 0)` at `(p, a)` in the direction `(dp, da)` has norm at most
`K ‖dp‖² ‖a‖ + K ‖da‖² + K ‖dp‖ ‖da‖`. -/
theorem norm_bounds_sub_zero_of_iteratedFDeriv_le {Λ E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set Λ} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {f : Λ × E → F} (hf : ContDiffOn ℝ 3 f (S ×ˢ B)) {K : ℝ}
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ k f w‖ ≤ K)
    (h0 : (0 : E) ∈ B) {p dp : Λ} {a da : E} (hp : p ∈ S) (ha : a ∈ B) :
    ‖f (p, a) - f (p, 0)‖ ≤ K * ‖a‖ ∧
      ‖fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0)‖ ≤ K * ‖a‖ * ‖dp‖ + K * ‖da‖ ∧
      (p + dp ∈ S → a + da ∈ B → ‖(f (p + dp, a + da) - f (p + dp, 0)) - (f (p, a) - f (p, 0)) -
          (fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0))‖ ≤
        K * ‖dp‖ ^ 2 * ‖a‖ + K * ‖da‖ ^ 2 + K * ‖dp‖ * ‖da‖) := by
  sorry

end Nemytskii
