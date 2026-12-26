import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace JHolomorphic

open Metric Filter Topology

/-- A holomorphic map `f` on a disc around `0` such that for every `N` there is a bound
`‖f z‖ ≤ C ‖z‖ ^ N` near `0` vanishes on a neighbourhood of `0`. -/
theorem eventuallyEq_zero_of_forall_norm_le_pow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (r : ℝ) (hr : 0 < r) (f : ℂ → F)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ N : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ z ∈ ball (0 : ℂ) δ, ‖f z‖ ≤ C * ‖z‖ ^ N) :
    f =ᶠ[𝓝 0] 0 := by
  sorry

end JHolomorphic
