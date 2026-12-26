import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Two maps that are `C^∞` on a disc around `0` and whose derivatives of all orders agree at `0`
differ by at most `C ‖z‖ ^ N` near `0`, for every `N`. -/
theorem exists_norm_sub_le_pow_of_iteratedFDeriv_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (r : ℝ) (hr : 0 < r) (u v : ℂ → F)
    (hu : ContDiffOn ℝ ∞ u (ball 0 r)) (hv : ContDiffOn ℝ ∞ v (ball 0 r))
    (hD : ∀ m : ℕ, iteratedFDeriv ℝ m u 0 = iteratedFDeriv ℝ m v 0) :
    ∀ N : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ z ∈ ball (0 : ℂ) δ, ‖u z - v z‖ ≤ C * ‖z‖ ^ N := by
  sorry

end JHolomorphic
