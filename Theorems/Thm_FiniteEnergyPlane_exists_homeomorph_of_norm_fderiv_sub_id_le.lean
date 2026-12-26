import Mathlib

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- A smooth self-map `ψ` of a nontrivial finite-dimensional real normed space whose derivative
satisfies `‖Dψ(z) - id‖ ≤ 1/2` at every point is a homeomorphism (with underlying map `ψ`) whose
inverse is smooth. -/
theorem exists_homeomorph_of_norm_fderiv_sub_id_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (ψ : E → E) (hψ : ContDiff ℝ ∞ ψ)
    (hD : ∀ z, ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ e : E ≃ₜ E, (⇑e = ψ) ∧ ContDiff ℝ ∞ (e.symm : E → E) := by
  sorry

end FiniteEnergyPlane
