import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Theorems.Thm_FiniteEnergyPlane_exists_isCRAsymptotic_isNondegenerate_of_tendstoZeroCInfty
import Theorems.Thm_FiniteEnergyPlane_exists_density_and_periodic_eq_zero_of_fderiv_eq_reeb
import Theorems.Thm_FiniteEnergyPlane_exists_tendstoZeroCInfty_crCoeff_graphChart

section




namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem exists_isCRAsymptotic_isNondegenerate_graphChart_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H) (hQ : Q.IsNondegenerate)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ),
      IsCRAsymptotic E B w₀ S N ∧ CauchyRiemannIndex.IsNondegenerate S := by
  have hc : 0 < c := hΦ.1
  obtain ⟨c₀, y, X, Einf, ⟨hy, hX, hyp, hXp, hyS, hy0, hX0, hyX, hyi⟩, hEs, hEp, hsq, hEl, hBl⟩ :=
    exists_tendstoZeroCInfty_crCoeff_graphChart H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ σ E B hEB hE hB w₀ hw₀ Q hend
  obtain ⟨⟨a, has, hap, ha0, had⟩, hper⟩ := exists_density_and_periodic_eq_zero_of_fderiv_eq_reeb H hH Q hQ c hc c₀
    y X hy hX hyp hyS hy0 hX0 hyX hyi
  have hU : IsOpen (Set.univ ×ˢ ball (0 : ℂ) c : Set (ℝ × ℂ)) := isOpen_univ.prod isOpen_ball
  have hD : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ X (t, 0) := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp t (g := fderiv ℝ X) (f := fun t : ℝ => (t, (0 : ℂ)))
      ((hX.contDiffAt (hU.mem_nhds ⟨trivial, mem_ball_self hc⟩)).fderiv_right (by simp))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hDp : ∀ t : ℝ, fderiv ℝ X (t + 1, 0) = fderiv ℝ X (t, 0) := fun t => by
    have e : (fun q : ℝ × ℂ => X (q + (1, 0))) = X := by
      ext1 ⟨s, b⟩
      show X (s + 1, b + 0) = _
      rw [add_zero, hXp]
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := X) (x := ((t, 0) : ℝ × ℂ)) (1, 0)
    rw [e] at h
    rw [h]
    simp
  exact exists_isCRAsymptotic_isNondegenerate_of_tendstoZeroCInfty E B w₀ Einf (fun t => (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    ((fderiv ℝ X (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) hEs
    (contDiff_const.clm_comp (hD.clm_comp contDiff_const)) hEp (fun t => by simp only [hDp t]) hsq hEl hBl a has hap ha0
    had hper

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H) (hQ : Q.IsNondegenerate)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ),
      IsCRAsymptotic E B w₀ S N ∧ CauchyRiemannIndex.IsNondegenerate S :=
  exists_isCRAsymptotic_isNondegenerate_graphChart_aux H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ σ E B hEB hE hB w₀ hw₀ Q hQ hend

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Asymptotics of the linearized graph operator at a puncture over a nondegenerate orbit.** Let `Φ` be a graph
chart around the `J̃`-holomorphic punctured disk `(Γ₀, u₀)`, and `E, B` smooth coefficients which on the closed
unit disk minus `Γ₀` are the fibre part of `Φ^* J̃` at `b = 0` and the fibre derivative at `b = 0` of the fibre
component of `(Φ^* J̃)(1, 0)`. If `u₀` is negatively asymptotic at `w₀ ∈ Γ₀` to a nondegenerate periodic Reeb
orbit, then in some frame `N` the operator with coefficients `E, B` is asymptotic at `w₀` to
`∂ₛ + J₀ ∂ₜ + S(t)`, with a loop `S` of symmetric matrices such that `-J₀ ∂ₜ - S` is nondegenerate. -/
theorem exists_isCRAsymptotic_isNondegenerate_graphChart (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (hu₀ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 \ Γ₀) u₀)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hE : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ v : ℂ, E z v = ((fderiv ℝ Φ (z, 0)).inverse
      (Jtilde H J (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (0, v)))).2)
    (hB : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), B z = fderiv ℝ (fun b : ℂ =>
      ((fderiv ℝ Φ (z, b)).inverse (Jtilde H J (Φ (z, b)) (fderiv ℝ Φ (z, b) (1, 0)))).2) 0)
    (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H) (hQ : Q.IsNondegenerate)
    (hend : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ (S : ℝ → CauchyRiemannIndex.Mat 1) (N : ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ),
      IsCRAsymptotic E B w₀ S N ∧ CauchyRiemannIndex.IsNondegenerate S := by
  first
  | exact _root_.solution H hH J hJ e ρ Γ₀ u₀ hΓ hu₀ c Φ hΦ σ E B hEB hE hB w₀ hw₀ Q hQ hend
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
