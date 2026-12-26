import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the weighted graph Cauchy–Riemann jet
in the weighted variables `(b, X, Y) = (v, w Dv, w² D²v)`, `w = cylWeight Γ₀`, equals the
unweighted jet (`Γ₀ = ∅`) at `0` of the chart rescaled by the weight in the base and by a constant
`c` in the target, `q ↦ c • Φ (z + w(z) q.1, q.2)`, up to the term `Dw(z) ⊗ G` of the weight
derivative. Here `J̃` is invariant under `y ↦ c • y`. -/
theorem graphDbarJet_weight_rescale (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (c : ℝ)
    (hc : c ≠ 0) (hJt : ∀ y : V 1, Jt (c • y) = Jt y) (Γ₀ : Finset ℂ) (z : ℂ)
    (hz : z ∉ (Γ₀ : Set ℂ)) (b : ℂ) (X : ℂ [×1]→L[ℝ] ℂ) (Y : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b ((cylWeight Γ₀ z)⁻¹ • X) (((cylWeight Γ₀ z)⁻¹) ^ 2 • Y) =
      ((graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).1,
        (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
          b X Y).2 +
          (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm ((fderiv ℝ (cylWeight Γ₀) z).smulRight
            (graphDbarJet (fun q : ℂ × ℂ => c • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) Jt ∅ 0
              b X Y).1)) := by
  sorry

end FiniteEnergyPlane
