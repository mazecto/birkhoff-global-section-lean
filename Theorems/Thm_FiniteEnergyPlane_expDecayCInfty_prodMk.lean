import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- If `f₁ : ℝ × ℝ → F` and `f₂ : ℝ × ℝ → G` decay like `e^{-bs}` in `C^∞`, uniformly in `t`, then so
does `p ↦ (f₁ p, f₂ p)`. -/
theorem expDecayCInfty_prodMk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ : ℝ × ℝ → F} {f₂ : ℝ × ℝ → G} {b : ℝ}
    (h₁ : ExpDecayCInfty f₁ b) (h₂ : ExpDecayCInfty f₂ b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => (f₁ p, f₂ p)) b := by
  sorry

end FiniteEnergyPlane
