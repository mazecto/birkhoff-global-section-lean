import Mathlib

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff

namespace FiniteEnergyPlane

/-- For `F : H → ℝ → G` jointly `C^∞` with `H` finite-dimensional, a bound on the `k`-th
`x`-derivative of `F x t` for `t ∈ [0, 1]` bounds the `k`-th derivative of `x ↦ ∫₀¹ F x t dt`. -/
theorem norm_iteratedFDeriv_intervalIntegral_le {H G : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {F : H → ℝ → G} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (k : ℕ)
    (x : H) (C : ℝ) (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun x => F x t) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun x => ∫ t in (0 : ℝ)..1, F x t) x‖ ≤ C := by
  sorry

end FiniteEnergyPlane
