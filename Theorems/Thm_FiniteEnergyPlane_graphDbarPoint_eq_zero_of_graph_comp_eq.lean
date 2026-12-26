import Definitions.Def_FiniteEnergyPlane_GraphChart

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

private theorem graphDbarPoint_eq_zero_of_graph_comp_eq_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : ℂ → V 1) (v pr : ℂ → ℂ) (z : ℂ) (hpr : DifferentiableAt ℝ pr z)
    (hprb : Function.Bijective (fderiv ℝ pr z)) (hv : DifferentiableAt ℝ v (pr z))
    (hΦ : DifferentiableAt ℝ Φ (pr z, v (pr z)))
    (hΦb : Function.Bijective (fderiv ℝ Φ (pr z, v (pr z))))
    (hU : ∀ᶠ x in 𝓝 z, Φ (pr x, v (pr x)) = U x)
    (hinv : ∀ a : ℂ, ∃ a' : ℂ, Jt (U z) (fderiv ℝ U z a) = fderiv ℝ U z a') :
    graphDbarPoint Φ Jt (pr z, v (pr z), iteratedFDeriv ℝ 1 v (pr z)) = 0 := by
  have hgr : HasFDerivAt (fun y : ℂ => (y, v y))
      ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v (pr z))) (pr z) :=
    (hasFDerivAt_id _).prodMk hv.hasFDerivAt
  have hcomp : HasFDerivAt (fun x => Φ (pr x, v (pr x)))
      ((fderiv ℝ Φ (pr z, v (pr z))).comp
        (((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v (pr z))).comp (fderiv ℝ pr z))) z :=
    HasFDerivAt.comp z (f := fun x => (pr x, v (pr x))) hΦ.hasFDerivAt
      (HasFDerivAt.comp z (f := pr) hgr hpr.hasFDerivAt)
  have hDU : fderiv ℝ U z = (fderiv ℝ Φ (pr z, v (pr z))).comp
        (((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v (pr z))).comp (fderiv ℝ pr z)) := by
    rw [← hcomp.fderiv]
    exact (Filter.EventuallyEq.fderiv_eq hU).symm
  have hP : continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v (pr z)) =
      fderiv ℝ v (pr z) := by
    ext <;> simp [iteratedFDeriv_one_apply]
  obtain ⟨a, ha⟩ := hprb.2 1
  obtain ⟨a', ha'⟩ := hinv a
  have hUz : Φ (pr z, v (pr z)) = U z := hU.self_of_nhds
  let E := ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ (pr z, v (pr z)))
    (LinearMap.ker_eq_bot.2 hΦb.1) (LinearMap.range_eq_top.2 hΦb.2)
  have hE : (E : ℂ × ℂ →L[ℝ] V 1) = fderiv ℝ Φ (pr z, v (pr z)) := by
    ext <;> rfl
  have h1 : Jt (Φ (pr z, v (pr z))) (fderiv ℝ Φ (pr z, v (pr z)) (1, fderiv ℝ v (pr z) 1)) =
      fderiv ℝ Φ (pr z, v (pr z)) (fderiv ℝ pr z a', fderiv ℝ v (pr z) (fderiv ℝ pr z a')) := by
    rw [hDU] at ha'
    simpa [ha, hUz] using ha'
  simp only [graphDbarPoint, hP, h1]
  rw [← hE, ContinuousLinearMap.inverse_equiv]
  simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : ℂ → V 1) (v pr : ℂ → ℂ) (z : ℂ) (hpr : DifferentiableAt ℝ pr z)
    (hprb : Function.Bijective (fderiv ℝ pr z)) (hv : DifferentiableAt ℝ v (pr z))
    (hΦ : DifferentiableAt ℝ Φ (pr z, v (pr z)))
    (hΦb : Function.Bijective (fderiv ℝ Φ (pr z, v (pr z))))
    (hU : ∀ᶠ x in 𝓝 z, Φ (pr x, v (pr x)) = U x)
    (hinv : ∀ a : ℂ, ∃ a' : ℂ, Jt (U z) (fderiv ℝ U z a) = fderiv ℝ U z a') :
    graphDbarPoint Φ Jt (pr z, v (pr z), iteratedFDeriv ℝ 1 v (pr z)) = 0 :=
  graphDbarPoint_eq_zero_of_graph_comp_eq_aux Φ Jt U v pr z hpr hprb hv hΦ hΦb hU hinv

end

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
  first
  | exact _root_.solution Φ Jt U v pr z hpr hprb hv hΦ hΦb hU hinv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
