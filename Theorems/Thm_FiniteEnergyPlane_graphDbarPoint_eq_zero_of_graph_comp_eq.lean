import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- A graph that parametrizes a map with `Jt`-invariant tangent planes has zero fibre defect: if
`Φ (pr x, v (pr x)) = U x` near `z`, the derivatives of `pr` at `z` and of `Φ` at `(pr z, v (pr z))` are bijective, and the
range of `DU(z)` is invariant under `Jt (U z)`, then `graphDbarPoint Φ Jt` vanishes at `(pr z, v (pr z), Dv (pr z))`. -/
theorem graphDbarPoint_eq_zero_of_graph_comp_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : ℂ → V 1) (v pr : ℂ → ℂ) (z : ℂ) (hpr : DifferentiableAt ℝ pr z)
    (hprb : Function.Bijective (fderiv ℝ pr z)) (hv : DifferentiableAt ℝ v (pr z))
    (hΦ : DifferentiableAt ℝ Φ (pr z, v (pr z)))
    (hΦb : Function.Bijective (fderiv ℝ Φ (pr z, v (pr z))))
    (hU : ∀ᶠ x in 𝓝 z, Φ (pr x, v (pr x)) = U x)
    (hinv : ∀ a : ℂ, ∃ a' : ℂ, Jt (U z) (fderiv ℝ U z a) = fderiv ℝ U z a') :
    graphDbarPoint Φ Jt (pr z, v (pr z), iteratedFDeriv ℝ 1 v (pr z)) = 0 := by
  sorry

end FiniteEnergyPlane
