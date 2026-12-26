import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_memLp_cylDiskMeasure_of_rpow_bound
import Theorems.Thm_FiniteEnergyPlane_exists_rpow_bound_xiPart_ds_near_puncture
import Theorems.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_near_puncture
import Theorems.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff

section




/-! # The weighted `ξ`-part of `∂ₛu₀` in a graph chart is in `L⁴` -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KUNB

/-- From a lower bound of the rescaled derivative to a bound of the fibre part of the inverse. -/
private lemma norm_snd_inverse_le (Φ : ℂ × ℂ → V 1) (z : ℂ) (lam N C : ℝ) (hl : lam ≠ 0) (hN : 0 < N)
    (hC : 0 ≤ C) (hd : DifferentiableAt ℝ Φ (z, 0)) (hb : Function.Bijective (fderiv ℝ Φ (z, 0)))
    (h : ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
      N⁻¹ • Φ (z + (lam : ℂ) * q.1, q.2)) (0, 0) v‖) :
    ‖(ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Φ (z, 0)).inverse‖ ≤ C * N⁻¹ := by
  set D := fderiv ℝ Φ (z, 0) with hD
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := hb.2 X
  have hinv : D.inverse (D (a, b)) = (a, b) := by
    let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2)
    have hE : (E : ℂ × ℂ →L[ℝ] V 1) = D := ContinuousLinearMap.ext fun _ => rfl
    rw [← hE, ContinuousLinearMap.inverse_equiv]
    exact E.symm_apply_apply _
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
  let S : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    ((lam • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hi : HasFDerivAt (fun q : ℂ × ℂ => (z + (lam : ℂ) * q.1, q.2)) S (0, 0) := by
    have h1 : (fun q : ℂ × ℂ => (z + (lam : ℂ) * q.1, q.2)) = fun q => (z, (0 : ℂ)) + S q := by
      funext q; simp [S]
    rw [h1]
    exact (S.hasFDerivAt).const_add _
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => N⁻¹ • Φ (z + (lam : ℂ) * q.1, q.2))
      (N⁻¹ • D.comp S) (0, 0) := by
    have h3 : HasFDerivAt Φ D ((fun q : ℂ × ℂ => (z + (lam : ℂ) * q.1, q.2)) (0, 0)) := by
      simpa using hd.hasFDerivAt
    exact HasFDerivAt.const_smul (HasFDerivAt.comp ((0, 0) : ℂ × ℂ) h3 hi) N⁻¹
  have h4 := h (((lam : ℂ))⁻¹ * a, b)
  rw [h2.fderiv] at h4
  have h5 : S (((lam : ℂ))⁻¹ * a, b) = (a, b) := by
    simp [S, mul_inv_cancel_left₀ hl']
  have h6 : (N⁻¹ • D.comp S) (((lam : ℂ))⁻¹ * a, b) = N⁻¹ • D (a, b) := by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, h5]
  rw [h6, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le)] at h4
  rw [ContinuousLinearMap.comp_apply, hinv]
  calc ‖b‖ ≤ ‖(((lam : ℂ))⁻¹ * a, b)‖ :=
        norm_snd_le ((((lam : ℂ))⁻¹ * a, b) : ℂ × ℂ)
    _ ≤ C * (N⁻¹ * ‖D (a, b)‖) := h4
    _ = _ := by ring

end KUNB

open KUNB in
set_option maxHeartbeats 1000000 in
private theorem memLp_graphChart_xiPart_weight_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    MemLp (fun z : ℂ => cylWeight Γ₀ z *
      ‖(ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Φ (z, 0)).inverse‖ *
        ‖((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)))‖) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨hΓsub, hsm, hne, hhol, hE, -⟩ := hu₀
  obtain ⟨hc, R, hR, hΦs, hbij, hΦu, -⟩ := id hΦ
  have hO : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  have hcR : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ((z, 0) : ℂ × ℂ) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c := fun z hz =>
    ⟨⟨closedBall_subset_ball hR hz.1, hz.2⟩, mem_ball_self hc⟩
  set Pi : ℂ → V 1 := fun z => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
    Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)) with hPi
  set T : ℂ → V 1 →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Φ (z, 0)).inverse with hT
  have hin : Continuous fun z : ℂ => ((z, 0) : ℂ × ℂ) := by fun_prop
  have hdc : ContinuousOn (fun z : ℂ => fderiv ℝ Φ (z, 0)) (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    (hΦs.continuousOn_fderiv_of_isOpen hO (by simp)).comp hin.continuousOn hcR
  have hΦc : ContinuousOn (fun z : ℂ => Φ (z, 0)) (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    hΦs.continuousOn.comp hin.continuousOn hcR
  have hPic : ContinuousOn Pi (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
    have hJ1 := (contDiffOn_jtilde_of_contDiff H hH (fun _ => ContinuousLinearMap.id ℝ (V 1))
      contDiff_const).continuousOn
    have hJ2 := (contDiffOn_jtilde_of_contDiff H hH (fun _ => (0 : V 1 →L[ℝ] V 1))
      contDiff_const).continuousOn
    have hm : Set.MapsTo (fun z : ℂ => Φ (z, 0)) (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
        {y | y ≠ 0} := fun z hz => (hbij z (hcR z hz).1 0 (hcR z hz).2).1
    exact ((hJ1.comp hΦc hm).sub (hJ2.comp hΦc hm)).clm_apply (hdc.clm_apply continuousOn_const)
  have hTc : ContinuousOn T (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
    refine continuousOn_const.clm_comp fun z hz => ?_
    have hb := (hbij z (hcR z hz).1 0 (hcR z hz).2).2
    have hi : (fderiv ℝ Φ (z, 0)).IsInvertible :=
      ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
        (LinearMap.range_eq_top.2 hb.2), ContinuousLinearMap.ext fun _ => rfl⟩
    have h1 : ContinuousAt (ContinuousLinearMap.inverse : (ℂ × ℂ →L[ℝ] V 1) → V 1 →L[ℝ] ℂ × ℂ)
        (fderiv ℝ Φ (z, 0)) := (hi.contDiffAt_map_inverse (n := 0)).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => fderiv ℝ Φ (z, 0)) h1 (hdc z hz)
  have hw : Continuous (cylWeight Γ₀) := by unfold cylWeight; fun_prop
  refine memLp_cylDiskMeasure_of_rpow_bound Γ₀ _
    ((hw.continuousOn.mul hTc.norm).mul hPic.norm) fun w₀ hw₀ => ?_
  obtain ⟨Q, hQ⟩ := hend₀ w₀ hw₀
  obtain ⟨ε₁, hε₁, K', hK', hW⟩ := cylWeight_bounds_near_puncture Γ₀ w₀ hw₀
  obtain ⟨ε₂, hε₂, hε₂b⟩ := Metric.isOpen_iff.1 isOpen_ball w₀ (hΓsub hw₀)
  set r₁ := min ε₁ ε₂ with hr₁d
  have hr₁ : 0 < r₁ := lt_min hε₁ hε₂
  have hsub : ball w₀ r₁ \ {w₀} ⊆ ball 0 1 \ (Γ₀ : Set ℂ) := fun z hz => by
    have h1 : ‖z - w₀‖ < r₁ := by simpa [dist_eq_norm] using hz.1
    refine ⟨hε₂b (ball_subset_ball (min_le_right _ _) hz.1), (hW z ?_ ?_).1⟩
    · exact norm_pos_iff.2 (sub_ne_zero.2 hz.2)
    · exact h1.trans_le (min_le_left _ _)
  have hsub' : ball w₀ r₁ \ {w₀} ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) :=
    hsub.trans (Set.diff_subset_diff_left ball_subset_closedBall)
  have hfe : IsFiniteEnergyCurve H J₀ (ball w₀ r₁ \ {w₀}) u₀ :=
    ⟨hsm.mono hsub', fun y hy => hne y (hsub' hy), fun y hy => hhol y (hsub hy),
      lt_of_le_of_lt (iSup₂_mono fun _ _ => lintegral_mono_set hsub) hE⟩
  obtain ⟨δD, hδD, β, hβ, K₁, hDec⟩ := exists_rpow_bound_xiPart_ds_near_puncture H hH J₀ hJ₀
    u₀ w₀ r₁ hr₁ hfe Q (-1) (Or.inr rfl) hQ
  obtain ⟨εB, hεB, rB, hrB, hB⟩ :=
    graphChart_rescaled_bounds_near_puncture H hH e ρ Γ₀ u₀ hΓsub c Φ hΦ w₀ hw₀
  obtain ⟨C, hC⟩ := hB 0
  refine ⟨min r₁ (min δD εB), lt_min hr₁ (lt_min hδD hεB), β, hβ, K' * max C 0 * max K₁ 0,
    fun z hz0 hz => ?_⟩
  have hz1 := hz.trans_le (min_le_left _ _)
  have hz2 := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz3 := hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzm : z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    hsub ⟨by simpa [dist_eq_norm] using hz1, fun h => by
      rw [Set.mem_singleton_iff.1 h, sub_self, norm_zero] at hz0; exact lt_irrefl _ hz0⟩
  have hzc : z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨ball_subset_closedBall hzm.1, hzm.2⟩
  obtain ⟨-, hW1, hW2, -⟩ := hW z hz0 (hz1.trans_le (min_le_left _ _))
  have hwpos : 0 < cylWeight Γ₀ z := lt_of_lt_of_le (by positivity) hW1
  have hΦ0 : 0 < ‖Φ (z, 0)‖ := norm_pos_iff.2 (hbij z (hcR z hzc).1 0 (hcR z hzc).2).1
  have hdΦ : DifferentiableAt ℝ Φ (z, 0) :=
    (hΦs.contDiffAt (hO.mem_nhds (hcR z hzc))).differentiableAt (by simp)
  have hTb : ‖T z‖ ≤ max C 0 * ‖Φ (z, 0)‖⁻¹ := by
    refine norm_snd_inverse_le Φ z (cylWeight Γ₀ z) _ _ hwpos.ne' hΦ0 (le_max_right _ _) hdΦ
      (hbij z (hcR z hzc).1 0 (hcR z hzc).2).2 fun v => ?_
    exact ((hC z hz0 hz3).2.2 0 (mem_ball_self hrB)).2.2.2 v |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hdu : fderiv ℝ Φ (z, 0) (1, 0) = fderiv ℝ u₀ z 1 := by
    have hev : u₀ =ᶠ[𝓝 z] fun ζ => Φ (ζ, 0) := by
      filter_upwards [(isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).mem_nhds hzm] with ζ hζ
      exact (hΦu ζ ⟨ball_subset_closedBall hζ.1, hζ.2⟩).symm
    have h1 : HasFDerivAt (fun ζ : ℂ => Φ (ζ, 0))
        ((fderiv ℝ Φ (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
      HasFDerivAt.comp z hdΦ.hasFDerivAt (hasFDerivAt_prodMk_left z 0)
    rw [hev.fderiv_eq, h1.fderiv]; simp
  have hPb : ‖Pi z‖ ≤ max K₁ 0 * ‖Φ (z, 0)‖ * ‖z - w₀‖ ^ (β - 1) := by
    have h1 := (hDec z hz0 hz2).1
    rw [← hdu, ← hΦu z hzc] at h1
    refine h1.trans ?_
    gcongr
    exact le_max_left _ _
  have hrp : ‖z - w₀‖ * ‖z - w₀‖ ^ (β - 1) = ‖z - w₀‖ ^ β := by
    rw [Real.rpow_sub_one hz0.ne', mul_div_cancel₀ _ hz0.ne']
  show ‖cylWeight Γ₀ z * ‖T z‖ * ‖Pi z‖‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  calc cylWeight Γ₀ z * ‖T z‖ * ‖Pi z‖
      ≤ (K' * ‖z - w₀‖) * (max C 0 * ‖Φ (z, 0)‖⁻¹) *
          (max K₁ 0 * ‖Φ (z, 0)‖ * ‖z - w₀‖ ^ (β - 1)) := by gcongr
    _ = K' * max C 0 * max K₁ 0 * (‖Φ (z, 0)‖⁻¹ * ‖Φ (z, 0)‖) *
          (‖z - w₀‖ * ‖z - w₀‖ ^ (β - 1)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hΦ0.ne', hrp, mul_one]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    MemLp (fun z : ℂ => cylWeight Γ₀ z *
      ‖(ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Φ (z, 0)).inverse‖ *
        ‖((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)))‖) 4 (cylDiskMeasure Γ₀) :=
  memLp_graphChart_xiPart_weight_aux H hH J₀ hJ₀ e ρ z₀ Γ₀ u₀ hu₀ hend₀ c Φ hΦ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For a graph chart `Φ` around a punctured disk `(Γ₀, u₀)` with nondegenerate negative ends, the
function `w(z) ‖pr₂ ∘ DΦ(z, 0)⁻¹‖ ‖π(z)‖` is in `L⁴(cylDiskMeasure Γ₀)`, where `w = cylWeight Γ₀` and
`π(z) = (J̃_{id} - J̃_0)(Φ (z, 0)) (DΦ(z, 0) (1, 0))` is the `ξ`-part of `∂ₛu₀`. -/
theorem memLp_graphChart_xiPart_weight (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hu₀ : IsDiskCurve H J₀ e z₀ (ball 0 ρ) Γ₀ u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    MemLp (fun z : ℂ => cylWeight Γ₀ z *
      ‖(ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ Φ (z, 0)).inverse‖ *
        ‖((Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Φ (z, 0)) -
            Jtilde H (fun _ => 0) (Φ (z, 0))) (fderiv ℝ Φ (z, 0) (1, 0)))‖) 4 (cylDiskMeasure Γ₀) := by
  first
  | exact _root_.solution H hH J₀ hJ₀ e ρ z₀ Γ₀ u₀ hu₀ hend₀ c Φ hΦ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
