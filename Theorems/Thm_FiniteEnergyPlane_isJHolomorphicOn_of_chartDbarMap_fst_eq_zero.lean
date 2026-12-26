import Definitions.Def_FiniteEnergyPlane_DiskSobolevJets
import Theorems.Thm_FiniteEnergyPlane_chartDbarPoint_eq_dbarJ
import Theorems.Thm_FiniteEnergyPlane_memLp_four_diskMeasure_of_continuousOn
import Theorems.Thm_FiniteEnergyPlane_eqOn_closedBall_of_ae_eq_diskMeasure

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem isJHolomorphicOn_of_chartDbarMap_fst_eq_zero_aux (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (_hO : IsOpen O) (hJ : ContinuousOn J O)
    (x : DiskJet2) (v : ℂ → V 1) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hv0 : (x.1 : ℂ → V 1) =ᵐ[diskMeasure] v)
    (hv1 : (x.2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v)
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hvO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ∈ O)
    (h0 : (chartDbarMap Φ J x).1 = 0) :
    JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, v z)) := by
  set u : ℂ → V 1 := fun z => Φ (z, v z) with hu_def
  have hu : ContDiffOn ℝ 1 u (closedBall 0 1) :=
    (hΦ.of_le (by exact_mod_cast le_top)).comp (contDiffOn_id.prodMk hv)
      (fun z hz => Set.mk_mem_prod hz (hvr z hz))
  have hUD : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hnhds : ∀ z ∈ ball (0 : ℂ) 1, closedBall (0 : ℂ) 1 ∈ 𝓝 z := fun z hz =>
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hdu : ContinuousOn (fderivWithin ℝ u (closedBall 0 1)) (closedBall 0 1) :=
    hu.continuousOn_fderivWithin hUD le_rfl
  let g : ℂ → V 1 := fun z => fderivWithin ℝ u (closedBall 0 1) z 1 +
    J (u z) (fderivWithin ℝ u (closedBall 0 1) z Complex.I)
  have hg : ContinuousOn g (closedBall 0 1) :=
    (hdu.clm_apply continuousOn_const).add
      ((hJ.comp hu.continuousOn (fun z hz => hvO z hz)).clm_apply
        (hdu.clm_apply continuousOn_const))
  have hgd : ∀ z ∈ ball (0 : ℂ) 1, g z = JHolomorphic.dbarJ J u z := fun z hz => by
    simp only [g, JHolomorphic.dbarJ, fderivWithin_of_mem_nhds (hnhds z hz)]
  have hae : (fun z => (chartDbarJet Φ J z (x.1 z) (x.2.1 z) (x.2.2 z)).1) =ᵐ[diskMeasure] g := by
    filter_upwards [hv0, hv1, ae_restrict_mem measurableSet_ball] with z h1 h2 hz
    have hvd : DifferentiableAt ℝ v z :=
      (hv.contDiffAt (hnhds z hz)).differentiableAt (by simp)
    have hΦd : DifferentiableAt ℝ Φ (z, v z) :=
      (hΦ.contDiffAt (prod_mem_nhds (hnhds z hz)
        (isOpen_ball.mem_nhds (hvr z (ball_subset_closedBall hz))))).differentiableAt (by simp)
    have hP : HasFDerivAt v
        (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (iteratedFDeriv ℝ 1 v z)) z := by
      have he : continuousMultilinearCurryFin1 ℝ ℂ (V 1) (iteratedFDeriv ℝ 1 v z)
          = fderiv ℝ v z := by
        refine ContinuousLinearMap.ext fun m => ?_
        rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rfl
      rw [he]
      exact hvd.hasFDerivAt
    rw [hgd z hz, h1, h2]
    exact chartDbarPoint_eq_dbarJ Φ J v _ z hP hΦd
  have hmem : MemLp (fun z => (chartDbarJet Φ J z (x.1 z) (x.2.1 z) (x.2.2 z)).1) 4 diskMeasure :=
    (memLp_congr_ae hae).2 (memLp_four_diskMeasure_of_continuousOn g hg)
  have hz0 : (fun z => (chartDbarJet Φ J z (x.1 z) (x.2.1 z) (x.2.2 z)).1) =ᵐ[diskMeasure] 0 := by
    have h := h0
    simp only [chartDbarMap, diskLpOrZero, dif_pos hmem] at h
    have h' := hmem.coeFn_toLp
    rw [h] at h'
    exact h'.symm.trans (Lp.coeFn_zero _ _ _)
  have hg0 := eqOn_closedBall_of_ae_eq_diskMeasure g (fun _ => 0) hg continuousOn_const
    (hae.symm.trans hz0)
  intro z hz
  exact ⟨(hu.contDiffAt (hnhds z hz)).differentiableAt (by simp),
    (hgd z hz).symm.trans (hg0 (ball_subset_closedBall hz))⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContinuousOn J O)
    (x : DiskJet2) (v : ℂ → V 1) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hv0 : (x.1 : ℂ → V 1) =ᵐ[diskMeasure] v)
    (hv1 : (x.2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v)
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hvO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ∈ O)
    (h0 : (chartDbarMap Φ J x).1 = 0) :
    JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, v z)) :=
  isJHolomorphicOn_of_chartDbarMap_fst_eq_zero_aux Φ r hΦ J O hO hJ x v hv hv0 hv1 hvr hvO h0

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- zeros of the chart Cauchy–Riemann map with a `C¹` representative are holomorphic. Let `Φ` be
smooth on `D × B_r` and `J` continuous on an open set `O`. Let `x = (x₀, x₁, x₂)` be an `L⁴` 2-jet and
`v` a map `C¹` on `D` with `x₀ = v` and `x₁ = Dv` a.e. on the open disk, `v(D) ⊆ B_r` and
`Φ(z, v z) ∈ O` on `D`. If the first component of `chartDbarMap Φ J x` vanishes, then
`z ↦ Φ(z, v z)` is `J`-holomorphic on the open unit disk. -/
theorem isJHolomorphicOn_of_chartDbarMap_fst_eq_zero (Φ : ℂ × V 1 → V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J : V 1 → V 1 →L[ℝ] V 1) (O : Set (V 1)) (hO : IsOpen O) (hJ : ContinuousOn J O)
    (x : DiskJet2) (v : ℂ → V 1) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hv0 : (x.1 : ℂ → V 1) =ᵐ[diskMeasure] v)
    (hv1 : (x.2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v)
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hvO : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ∈ O)
    (h0 : (chartDbarMap Φ J x).1 = 0) :
    JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, v z)) := by
  first
  | exact _root_.solution Φ r hΦ J O hO hJ x v hv hv0 hv1 hvr hvO h0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
