import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace JHolomorphic

/-- A real vector space `E` of dimension `2n` carrying a linear complex structure `J` (`J² = -1`)
admits a real-linear bijection `T : ℂⁿ → E` with `T (i w) = J (T w)` for all `w`. -/
theorem exists_bijective_clm_I_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (hn : Module.finrank ℝ E = 2 * n) (J : E →L[ℝ] E)
    (hJ : J.comp J = -ContinuousLinearMap.id ℝ E) :
    ∃ T : EuclideanSpace ℂ (Fin n) →L[ℝ] E, Function.Bijective T ∧
      ∀ w, T (Complex.I • w) = J (T w) := by
  sorry

end JHolomorphic
