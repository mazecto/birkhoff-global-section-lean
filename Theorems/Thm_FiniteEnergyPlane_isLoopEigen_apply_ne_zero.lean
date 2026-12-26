import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

/-- An eigenfunction of `-J₀ ∂ₜ - S∞` (for a continuous loop `S∞`) vanishes nowhere. -/
theorem isLoopEigen_apply_ne_zero {n : ℕ} (Sinf : ℝ → CauchyRiemannIndex.Mat n)
    (hSinf : Continuous Sinf) (μ : ℝ) (e : ℝ → CauchyRiemannIndex.Vec n)
    (he : IsLoopEigen Sinf μ e) (t : ℝ) : e t ≠ 0 := by
  sorry

end FiniteEnergyPlane
