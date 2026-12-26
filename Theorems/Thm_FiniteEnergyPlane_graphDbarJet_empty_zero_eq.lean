import Definitions.Def_FiniteEnergyPlane_GraphChart
import Mathlib

section




/-!
# The unweighted graph jet along a section with vanishing first derivative
-/

namespace FiniteEnergyPlane

private theorem graphDbarJet_empty_zero_eq_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) := by
  have hw : cylWeight (∅ : Finset ℂ) = fun _ => (1 : ℝ) := by
    funext w; simp [cylWeight]
  have hinc : HasFDerivAt (fun q : ℂ => (q, b, (0 : ℂ [×1]→L[ℝ] ℂ)))
      ((ContinuousLinearMap.id ℝ ℂ).prod 0) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ _)
  have hchain : HasFDerivAt (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0))
      ((fderiv ℝ (graphDbarPoint Φ Jt) (z, b, 0)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) z :=
    HasFDerivAt.comp z (g := graphDbarPoint Φ Jt) (f := fun q : ℂ => (q, b, (0 : ℂ [×1]→L[ℝ] ℂ)))
      h.hasFDerivAt hinc
  rw [hchain.fderiv]
  unfold graphDbarJet
  simp only [hw, one_smul, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_smulRight,
    zero_add, map_zero]
  congr 3
  ext <;> simp <;> rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) :=
  graphDbarJet_empty_zero_eq_aux Φ Jt z b h

end

namespace FiniteEnergyPlane

/-- The unweighted graph Cauchy–Riemann jet along a section with vanishing first and second
derivative at `z`. If the fibre defect `graphDbarPoint Φ Jt` is differentiable at `(z, b, 0)`, then
`graphDbarJet Φ Jt ∅ z b 0 0` is the pair consisting of the value at `z` of `g q = graphDbarPoint Φ Jt
(q, b, 0)` and of the derivative of `g` at `z` (as a `1`-multilinear map). -/
theorem graphDbarJet_empty_zero_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (z b : ℂ)
    (h : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, b, (0 : ℂ [×1]→L[ℝ] ℂ))) :
    graphDbarJet Φ Jt ∅ z b 0 0 = (graphDbarPoint Φ Jt (z, b, 0),
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
        (fderiv ℝ (fun q : ℂ => graphDbarPoint Φ Jt (q, b, 0)) z)) := by
  first
  | exact _root_.solution Φ Jt z b h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
