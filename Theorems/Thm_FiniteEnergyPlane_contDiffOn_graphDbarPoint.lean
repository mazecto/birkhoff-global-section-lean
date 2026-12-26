import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- **The fibre defect of graphs is smooth over a smooth local chart.** Let `U ⊆ ℂ × ℂ` and
`S ⊆ V 1` be open, `Φ` smooth on `U` with bijective derivative at every point of `U` and
`Φ (U) ⊆ S`, and `Jt` smooth on `S`. Then `graphDbarPoint Φ Jt` is smooth on the set of
`(z, b, P)` with `(z, b) ∈ U`. -/
theorem contDiffOn_graphDbarPoint (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (S : Set (V 1)) (hS : IsOpen S)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hbij : ∀ q ∈ U, Function.Bijective (fderiv ℝ Φ q))
    (hmaps : MapsTo Φ U S) (hJt : ContDiffOn ℝ ∞ Jt S) :
    ContDiffOn ℝ ∞ (graphDbarPoint Φ Jt) {q | (q.1, q.2.1) ∈ U} := by
  sorry

end FiniteEnergyPlane
