import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- The second component of `chartDbarJet` along a 2-jet `(w, P, Q)` with `Dw = P`, `DP = Q`
is the derivative of `z ↦ chartDbarPoint Φ J (z, w z, P z)`. -/
private theorem hasFDerivAt_chartDbarPoint_comp_aux (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ → ℂ [×1]→L[ℝ] V 1) (Q : ℂ → ℂ [×2]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (P z)) z)
    (hP : HasFDerivAt P (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) (Q z)) z)
    (hG : DifferentiableAt ℝ (chartDbarPoint Φ J) (z, w z, P z)) :
    HasFDerivAt (fun z' => chartDbarPoint Φ J (z', w z', P z'))
      (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (chartDbarJet Φ J z (w z) (P z) (Q z)).2) z := by
  have h := hG.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hw.prodMk hP))
  simp only [chartDbarJet, LinearIsometryEquiv.apply_symm_apply]
  exact h

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

private theorem solution (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ → ℂ [×1]→L[ℝ] V 1) (Q : ℂ → ℂ [×2]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (P z)) z)
    (hP : HasFDerivAt P (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) (Q z)) z)
    (hG : DifferentiableAt ℝ (chartDbarPoint Φ J) (z, w z, P z)) :
    HasFDerivAt (fun z' => chartDbarPoint Φ J (z', w z', P z'))
      (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (chartDbarJet Φ J z (w z) (P z) (Q z)).2) z :=
  hasFDerivAt_chartDbarPoint_comp_aux Φ J w P Q z hw hP hG

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- The second component of `chartDbarJet` along a 2-jet `(w, P, Q)` with `Dw = P`, `DP = Q`
is the derivative of `z ↦ chartDbarPoint Φ J (z, w z, P z)`. -/
theorem hasFDerivAt_chartDbarPoint_comp (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ → ℂ [×1]→L[ℝ] V 1) (Q : ℂ → ℂ [×2]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (P z)) z)
    (hP : HasFDerivAt P (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) (Q z)) z)
    (hG : DifferentiableAt ℝ (chartDbarPoint Φ J) (z, w z, P z)) :
    HasFDerivAt (fun z' => chartDbarPoint Φ J (z', w z', P z'))
      (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (chartDbarJet Φ J z (w z) (P z) (Q z)).2) z := by
  first
  | exact _root_.solution Φ J w P Q z hw hP hG
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
