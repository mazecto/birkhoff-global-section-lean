import Definitions.Def_FiniteEnergyPlane_GraphChart

section




namespace FiniteEnergyPlane

private theorem graphDbarJet_add_right_aux (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q Q' : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b P (Q + Q') =
      graphDbarJet Φ Jt Γ₀ z b P Q + graphDbarJet Φ Jt Γ₀ z b P Q' -
        graphDbarJet Φ Jt Γ₀ z b P 0 := by
  set L := fderiv ℝ (graphDbarPoint Φ Jt) (z, b, P)
  set P1 := continuousMultilinearCurryFin1 ℝ ℂ ℂ P
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ
  have hD : ∀ A B : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ),
      L.comp ((ContinuousLinearMap.id ℝ ℂ).prod (P1.prod (A + B))) =
        L.comp ((ContinuousLinearMap.id ℝ ℂ).prod (P1.prod A)) +
          L.comp ((ContinuousLinearMap.id ℝ ℂ).prod (P1.prod B)) -
            L.comp ((ContinuousLinearMap.id ℝ ℂ).prod (P1.prod 0)) := by
    intro A B
    ext h : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.id_apply]
    have hv : ((h, P1 h, A h + B h) : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ)) =
        (h, P1 h, A h) + (h, P1 h, B h) - (h, P1 h, 0) := by
      ext <;> simp
    rw [hv, map_sub, map_add]
  have hQ : e (Q + Q') = e Q + e Q' := e.map_add Q Q'
  have h0 : e 0 = 0 := e.map_zero
  simp only [graphDbarJet]
  rw [hQ, hD, h0]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.snd_sub, smul_add, smul_sub, LinearIsometryEquiv.map_add,
      LinearIsometryEquiv.map_sub]
    abel

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q Q' : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b P (Q + Q') =
      graphDbarJet Φ Jt Γ₀ z b P Q + graphDbarJet Φ Jt Γ₀ z b P Q' -
        graphDbarJet Φ Jt Γ₀ z b P 0 :=
  graphDbarJet_add_right_aux Φ Jt Γ₀ z b P Q Q'

end

namespace FiniteEnergyPlane

/-- **The graph Cauchy–Riemann jet is affine in the second derivative.** For any chart `Φ`, any
field `Jt` and any point data `(z, b, P)`, the map `Q ↦ graphDbarJet Φ Jt Γ₀ z b P Q` is affine:
`jet (Q + Q') = jet Q + jet Q' - jet 0`. -/
theorem graphDbarJet_add_right (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ)
    (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q Q' : ℂ [×2]→L[ℝ] ℂ) :
    graphDbarJet Φ Jt Γ₀ z b P (Q + Q') =
      graphDbarJet Φ Jt Γ₀ z b P Q + graphDbarJet Φ Jt Γ₀ z b P Q' -
        graphDbarJet Φ Jt Γ₀ z b P 0 := by
  first
  | exact _root_.solution Φ Jt Γ₀ z b P Q Q'
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
