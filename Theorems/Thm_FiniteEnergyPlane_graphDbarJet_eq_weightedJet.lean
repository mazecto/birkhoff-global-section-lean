import Definitions.Def_FiniteEnergyPlane_GraphChart

section




/-!
# `graphDbarJet` is the weighted 1-jet of the weighted graph defect
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KLJ

private lemma iter_one_eq (g : ℂ → ℂ) (z : ℂ) :
    iteratedFDeriv ℝ 1 g z = (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm (fderiv ℝ g z) := by
  ext m : 1
  rw [iteratedFDeriv_one_apply]
  rfl

private lemma curry_iter_one (g : ℂ → ℂ) (z : ℂ) :
    continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 g z) = fderiv ℝ g z := by
  rw [iter_one_eq, LinearIsometryEquiv.apply_symm_apply]

private lemma hasFDerivAt_iter_one {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z) :
    HasFDerivAt (iteratedFDeriv ℝ 1 v)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ (iteratedFDeriv ℝ 2 v z)) z := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 v) z :=
    hv.differentiableAt_iteratedFDeriv (by norm_num)
  have h2 := h1.hasFDerivAt
  rw [fderiv_iteratedFDeriv] at h2
  exact h2

end KLJ

open KLJ in
/-- At a point `z` where the weight and the graph defect are differentiable, `graphDbarJet` on the
2-jet of `v` is the weighted 1-jet of `g = w • graphDbarPoint Φ Jt (·, v ·, Dv ·)`. -/
private theorem graphDbarJet_eq_weightedJet_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v) (z : ℂ)
    (hw : DifferentiableAt ℝ (cylWeight Γ₀) z)
    (hG : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
      (cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z),
        cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z' => cylWeight Γ₀ z' •
          graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z) := by
  have hv1 : HasFDerivAt v (continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z)) z := by
    rw [curry_iter_one]
    exact (hv.differentiable (by simp) z).hasFDerivAt
  have hv2 := hasFDerivAt_iter_one ((hv.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 v).contDiffAt (x := z))
  have hc := hG.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hv1.prodMk hv2))
  have hprod := hw.hasFDerivAt.smul hc
  refine Prod.ext rfl ?_
  simp only [graphDbarJet]
  have hd : fderiv ℝ (fun z' => cylWeight Γ₀ z' •
      graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z =
      cylWeight Γ₀ z • ((fderiv ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod
          ((continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 v z)).prod
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
              (iteratedFDeriv ℝ 2 v z))))) +
        (fderiv ℝ (cylWeight Γ₀) z).smulRight
          (graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z)) :=
    hprod.fderiv
  rw [iter_one_eq (fun z' => cylWeight Γ₀ z' •
      graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z, hd, add_comm]

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

private theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v) (z : ℂ)
    (hw : DifferentiableAt ℝ (cylWeight Γ₀) z)
    (hG : DifferentiableAt ℝ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z)) :
    graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
      (cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z),
        cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (fun z' => cylWeight Γ₀ z' •
          graphDbarPoint Φ Jt (z', v z', iteratedFDeriv ℝ 1 v z')) z) :=
  graphDbarJet_eq_weightedJet_aux Φ Jt Γ₀ v hv z hw hG

end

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
  first
  | exact _root_.solution Φ Jt Γ₀ v hv z hw hG
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
