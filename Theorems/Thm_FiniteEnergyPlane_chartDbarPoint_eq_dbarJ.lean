import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

section

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint` of the 0- and 1-jet of a map `w` (differentiable at `z`) is `∂̄_J` of
`z ↦ Φ (z, w z)`, when `Φ` is differentiable at `(z, w z)`. -/
private theorem solution (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ [×1]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) P) z)
    (hΦ : DifferentiableAt ℝ Φ (z, w z)) :
    chartDbarPoint Φ J (z, w z, P) = JHolomorphic.dbarJ J (fun z' => Φ (z', w z')) z := by
  set L := continuousMultilinearCurryFin1 ℝ ℂ (V 1) P with hL
  have hΦd := hΦ.hasFDerivAt
  set D := fderiv ℝ Φ (z, w z) with hD
  have hu : HasFDerivAt (fun z' => Φ (z', w z'))
      (D.comp ((ContinuousLinearMap.id ℝ ℂ).prod L)) z :=
    hΦd.comp z ((hasFDerivAt_id z).prodMk hw)
  have hz : HasFDerivAt (fun z' => Φ (z', w z)) (D.comp (ContinuousLinearMap.inl ℝ ℂ (V 1))) z :=
    hΦd.comp z (hasFDerivAt_prodMk_left z (w z))
  have hwv : HasFDerivAt (fun w' => Φ (z, w')) (D.comp (ContinuousLinearMap.inr ℝ ℂ (V 1))) (w z) :=
    hΦd.comp (w z) (hasFDerivAt_prodMk_right z (w z))
  have hsplit : ∀ v : ℂ, (D.comp ((ContinuousLinearMap.id ℝ ℂ).prod L)) v =
      D.comp (ContinuousLinearMap.inl ℝ ℂ (V 1)) v + D.comp (ContinuousLinearMap.inr ℝ ℂ (V 1)) (L v) := by
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [chartDbarPoint, JHolomorphic.dbarJ]
  rw [hu.fderiv, hz.fderiv, hwv.fderiv, hsplit, hsplit]

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint` of the 0- and 1-jet of a map `w` (differentiable at `z`) is `∂̄_J` of
`z ↦ Φ (z, w z)`, when `Φ` is differentiable at `(z, w z)`. -/
theorem chartDbarPoint_eq_dbarJ (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ [×1]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) P) z)
    (hΦ : DifferentiableAt ℝ Φ (z, w z)) :
    chartDbarPoint Φ J (z, w z, P) = JHolomorphic.dbarJ J (fun z' => Φ (z', w z')) z := by
  first
  | exact _root_.solution Φ J w P z hw hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
