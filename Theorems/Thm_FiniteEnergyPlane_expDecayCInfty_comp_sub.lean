import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Exponential `C^∞` convergence on a cylindrical end is preserved by smooth maps. Let `g` be smooth
and `1`-periodic with values in an open set `U` on which `G` is smooth, and let `f(s, t) - g(t)` decay
like `e^{-bs}` in `C^∞`, `b > 0`. Then `G(f(s, t)) - G(g(t))` decays like `e^{-bs}` in `C^∞`. -/
theorem expDecayCInfty_comp_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E → F) (U : Set E) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (b : ℝ) (hb : 0 < b)
    (g : ℝ → E) (hg : ContDiff ℝ ∞ g) (hgper : Function.Periodic g 1) (hgU : ∀ t, g t ∈ U)
    (f : ℝ × ℝ → E) (hf : ExpDecayCInfty (fun p : ℝ × ℝ => f p - g p.2) b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => G (f p) - G (g p.2)) b := by
  sorry

end FiniteEnergyPlane
