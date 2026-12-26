import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open scoped ContDiff

/-- **The pointwise graph Cauchy–Riemann jet is the weighted 1-jet of the weighted defect.** For a
smooth `v : ℂ → ℂ` and a point `z` where the weight `cylWeight Γ₀` is differentiable and the fibre
defect `graphDbarPoint Φ Jt` is differentiable at `(z, v z, Dv z)`, the jet
`graphDbarJet Φ Jt Γ₀ z (v z) (Dv z) (D²v z)` equals `(g z, cylWeight Γ₀ z • Dg z)` for
`g = cylWeight Γ₀ • graphDbarPoint Φ Jt (·, v ·, Dv ·)`. -/
theorem graphDbarJet_eq_weightedJet (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v) (z : ℂ)
    (hw : DifferentiableAt ℝ (cylWeight Γ₀) z)
    (hG : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
      (cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z),
        cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z' => cylWeight Γ₀ z' •
          graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z) := by
  sorry

end FiniteEnergyPlane
