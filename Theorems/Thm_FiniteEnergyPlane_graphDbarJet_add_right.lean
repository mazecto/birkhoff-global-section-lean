import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- **The graph Cauchy–Riemann jet is affine in the second derivative.** For any chart `Φ`, any
field `Jt` and any point data `(z, b, P)`, the map `Q ↦ graphDbarJet Φ Jt Γ₀ z b P Q` is affine:
`jet (Q + Q') = jet Q + jet Q' - jet 0`. -/
theorem graphDbarJet_add_right (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q Q' : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b P (Q + Q') =
      graphDbarJet Φ Jt Γ₀ z b P Q + graphDbarJet Φ Jt Γ₀ z b P Q' -
        graphDbarJet Φ Jt Γ₀ z b P 0 := by
  sorry

end FiniteEnergyPlane
