import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

/-- Dependence of the graph fibre defect on the field, for a horizontal section. For fields
`J, J'`, a chart `Φ` and a point `(q, b)`, with `y = Φ (q, b)`, `D = DΦ(q, b)` and `x = proj H y`, the
defects of the horizontal graph through `(q, b)` for `J̃_J = Jtilde H J` and `J̃_{J'}` differ by the
second component of `D⁻¹ ((J x - J' x) (π))`, where `π = (J̃_{id} - J̃_0)(y) (D (1, 0))` (`id` and `0`
the constant fields; `D⁻¹` is `ContinuousLinearMap.inverse`, `0` if `D` is not invertible). -/
theorem graphDbarPoint_jtilde_zero_eq_add (H : V 1 → ℝ) (J J' : V 1 → V 1 →L[ℝ] V 1)
    (Φ : ℂ × ℂ → V 1) (q b : ℂ) :
    graphDbarPoint Φ (Jtilde H J) (q, b, 0) = graphDbarPoint Φ (Jtilde H J') (q, b, 0) +
      ((fderiv ℝ Φ (q, b)).inverse ((J (proj H (Φ (q, b))) - J' (proj H (Φ (q, b))))
        ((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (q, b)) -
          Jtilde H (fun _ => 0) (Φ (q, b))) (fderiv ℝ Φ (q, b) (1, 0))))).2 := by
  sorry

end FiniteEnergyPlane
