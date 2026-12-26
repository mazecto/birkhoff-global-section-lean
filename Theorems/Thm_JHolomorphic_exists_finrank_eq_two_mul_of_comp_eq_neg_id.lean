import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace JHolomorphic

/-- A finite-dimensional real normed space carrying a continuous linear map `J` with
`J ∘ J = -1` has even real dimension. -/
theorem exists_finrank_eq_two_mul_of_comp_eq_neg_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] E)
    (hJ : J.comp J = -ContinuousLinearMap.id ℝ E) :
    ∃ n : ℕ, Module.finrank ℝ E = 2 * n := by
  sorry

end JHolomorphic
