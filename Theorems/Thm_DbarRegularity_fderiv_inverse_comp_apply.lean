import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib

section




/-!
# Derivative of the pointwise inverse of a family of linear maps
-/

namespace DbarRegularity

private theorem fderiv_inverse_comp_apply_aux {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (D : E → F →L[ℝ] G) (x : E) (dD : E →L[ℝ] (F →L[ℝ] G))
    (hD : HasFDerivAt D dD x) (e : F ≃L[ℝ] G) (he : D x = e) :
    DifferentiableAt ℝ (fun q => (D q).inverse) x ∧
      ∀ h : E, fderiv ℝ (fun q => (D q).inverse) x h =
        -((e.symm : G →L[ℝ] F).comp ((dD h).comp (e.symm : G →L[ℝ] F))) := by
  have hinv : (D x).IsInvertible := ⟨e, he.symm⟩
  have hInvD : DifferentiableAt ℝ ContinuousLinearMap.inverse (D x) :=
    (hinv.contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun q => (D q).inverse) x :=
    DifferentiableAt.comp (g := ContinuousLinearMap.inverse) (f := D) x hInvD hD.differentiableAt
  refine ⟨hd, fun h => ?_⟩
  set Inv : E → (G →L[ℝ] F) := fun q => (D q).inverse with hInv_def
  set dInv := fderiv ℝ Inv x with hdInv_def
  have hInv : HasFDerivAt Inv dInv x := hd.hasFDerivAt
  have hInv0 : Inv x = (e.symm : G →L[ℝ] F) := by
    show (D x).inverse = _
    rw [he, ContinuousLinearMap.inverse_equiv]
  have hev : ∀ᶠ q in nhds x, (Inv q).comp (D q) = ContinuousLinearMap.id ℝ F := by
    have hopen := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := F) (F := G)
    have hmem : D x ∈ Set.range ((↑) : (F ≃L[ℝ] G) → (F →L[ℝ] G)) := ⟨e, he.symm⟩
    filter_upwards [hD.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with q hq
    obtain ⟨Eq, hEq⟩ := hq
    simp only [hInv_def]
    rw [← hEq, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_symm_comp_coe]
  have hcomp : HasFDerivAt (fun q => (Inv q).comp (D q))
      (0 : E →L[ℝ] (F →L[ℝ] F)) x :=
    (hasFDerivAt_const (ContinuousLinearMap.id ℝ F) x).congr_of_eventuallyEq hev
  have huniq := (hInv.clm_comp hD).unique hcomp
  have e1 := congrArg (fun L => L h) huniq
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply] at e1
  have hid : (D x).comp (Inv x) = ContinuousLinearMap.id ℝ G := by
    rw [hInv0, he, ContinuousLinearEquiv.coe_comp_coe_symm]
  have e3 : (dInv h).comp (D x) = -((Inv x).comp (dD h)) := eq_neg_of_add_eq_zero_right e1
  calc dInv h = ((dInv h).comp (D x)).comp (Inv x) := by
        rw [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id]
    _ = -(((Inv x).comp (dD h)).comp (Inv x)) := by rw [e3, ContinuousLinearMap.neg_comp]
    _ = _ := by rw [hInv0, ContinuousLinearMap.comp_assoc]

end DbarRegularity

open DbarRegularity

private theorem solution {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (D : E → F →L[ℝ] G) (x : E) (dD : E →L[ℝ] (F →L[ℝ] G))
    (hD : HasFDerivAt D dD x) (e : F ≃L[ℝ] G) (he : D x = e) :
    DifferentiableAt ℝ (fun q => (D q).inverse) x ∧
      ∀ h : E, fderiv ℝ (fun q => (D q).inverse) x h =
        -((e.symm : G →L[ℝ] F).comp ((dD h).comp (e.symm : G →L[ℝ] F))) :=
  fderiv_inverse_comp_apply_aux D x dD hD e he

end

namespace DbarRegularity

/-- Derivative of the pointwise inverse of a differentiable family of continuous linear maps. Let
`D : E → F →L[ℝ] G` have derivative `dD` at `x`, with `D x = e` a continuous linear equivalence and `F`
complete. Then `q ↦ (D q).inverse` is differentiable at `x`, and its derivative in the direction `h` is
`-(e⁻¹ ∘ dD h ∘ e⁻¹)`. -/
theorem fderiv_inverse_comp_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (D : E → F →L[ℝ] G) (x : E) (dD : E →L[ℝ] (F →L[ℝ] G))
    (hD : HasFDerivAt D dD x) (e : F ≃L[ℝ] G) (he : D x = e) :
    DifferentiableAt ℝ (fun q => (D q).inverse) x ∧
      ∀ h : E, fderiv ℝ (fun q => (D q).inverse) x h =
        -((e.symm : G →L[ℝ] F).comp ((dD h).comp (e.symm : G →L[ℝ] F))) := by
  first
  | exact _root_.solution D x dD hD e he
  | (apply _root_.solution <;> assumption)

end DbarRegularity
