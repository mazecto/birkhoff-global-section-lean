import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind_re_mul_add_im_mul_of_det_pos
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Theorems.Thm_FiniteEnergyPlane_im_conj_xiCoordC_mul
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_continuousAt_xiCoordC
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Mathlib.LinearAlgebra.Complex.Determinant

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma slfb_xiCoordC_lin (H : V 1 → ℝ) (x u w : V 1) (a b : ℝ) :
    xiCoordC H x (a • u + b • w) = (a : ℂ) * xiCoordC H x u + (b : ℂ) * xiCoordC H x w := by
  apply Complex.ext <;>
  simp [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.omega0, toR4] <;> ring

private lemma slfb_liouville_lin {n : ℕ} (x u w : V n) (a b : ℝ) :
    liouville x (a • u + b • w) = a * liouville x u + b * liouville x w := by
  simp only [liouville, omega0, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ k, j0 x k * (a * u k + b * w k) = a * ∑ k, j0 x k * u k + b * ∑ k, j0 x k * w k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

private lemma slfb_trace_eq (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

private lemma slfb_det_conj (V : ℂ → ℂ) (hV : Differentiable ℝ V) (z₀ : ℂ) :
    LinearMap.det (fderiv ℝ (fun z => starRingEnd ℂ (V z)) z₀ : ℂ →ₗ[ℝ] ℂ) =
      -LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ) := by
  have h : fderiv ℝ (fun z => starRingEnd ℂ (V z)) z₀ =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ V z₀) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z₀ (hV z₀).hasFDerivAt).fderiv
  have h2 : (fderiv ℝ (fun z => starRingEnd ℂ (V z)) z₀ : ℂ →ₗ[ℝ] ℂ) =
      Complex.conjAe.toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ) := by
    rw [h]; rfl
  rw [h2, LinearMap.det_comp, Complex.det_conjAe, neg_one_mul]

/-- Positive determinant, any sign `τ` of the frame. -/
private lemma slfb_local_pos (V p q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ) (hR : 0 < R) (hV : ContDiff ℝ 1 V)
    (hV0 : V z₀ = 0) (hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ))
    (hp : ContinuousOn p (ball z₀ R)) (hq : ContinuousOn q (ball z₀ R))
    (hpq : (starRingEnd ℂ (p z₀) * q z₀).im ≠ 0) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t =>
      ((V (z₀ + ccwLoop ρ t)).re : ℂ) * p (z₀ + ccwLoop ρ t) +
        ((V (z₀ + ccwLoop ρ t)).im : ℂ) * q (z₀ + ccwLoop ρ t))
      ((SignType.sign (starRingEnd ℂ (p z₀) * q z₀).im : SignType) : ℤ) := by
  rcases hpq.lt_or_gt with h | h
  · obtain ⟨r, hr, H⟩ := exists_hasLoopWind_re_mul_add_im_mul_of_det_pos V
      (fun z => starRingEnd ℂ (p z)) (fun z => starRingEnd ℂ (q z)) z₀ R hR hV hV0 hdet
      (Complex.continuous_conj.comp_continuousOn hp) (Complex.continuous_conj.comp_continuousOn hq)
      (by
        have : (starRingEnd ℂ (starRingEnd ℂ (p z₀)) * starRingEnd ℂ (q z₀)).im =
          -(starRingEnd ℂ (p z₀) * q z₀).im := by simp [Complex.mul_im]; ring
        rw [this]; linarith)
    refine ⟨r, hr, fun ρ hρ => ?_⟩
    have h1 := hasLoopWind_conj (H ρ hρ)
    have h2 : ((SignType.sign (starRingEnd ℂ (p z₀) * q z₀).im : SignType) : ℤ) = -1 := by
      rw [sign_neg h]; rfl
    rw [h2]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj] at h1
    exact h1
  · obtain ⟨r, hr, H⟩ := exists_hasLoopWind_re_mul_add_im_mul_of_det_pos V p q z₀ R hR hV hV0
      hdet hp hq h
    refine ⟨r, hr, fun ρ hρ => ?_⟩
    have h2 : ((SignType.sign (starRingEnd ℂ (p z₀) * q z₀).im : SignType) : ℤ) = 1 := by
      rw [sign_pos h]; rfl
    rw [h2]
    exact H ρ hρ

private lemma slfb_local (V p q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ) (hR : 0 < R) (hV : ContDiff ℝ 1 V)
    (hV0 : V z₀ = 0) (hdet : LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ) ≠ 0)
    (hp : ContinuousOn p (ball z₀ R)) (hq : ContinuousOn q (ball z₀ R))
    (hpq : (starRingEnd ℂ (p z₀) * q z₀).im ≠ 0) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t =>
      ((V (z₀ + ccwLoop ρ t)).re : ℂ) * p (z₀ + ccwLoop ρ t) +
        ((V (z₀ + ccwLoop ρ t)).im : ℂ) * q (z₀ + ccwLoop ρ t))
      (((SignType.sign (starRingEnd ℂ (p z₀) * q z₀).im : SignType) : ℤ) *
        ((SignType.sign (LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ)) : SignType) : ℤ)) := by
  rcases hdet.lt_or_gt with h | h
  · have hs : (starRingEnd ℂ (p z₀) * -q z₀).im = -(starRingEnd ℂ (p z₀) * q z₀).im := by simp
    obtain ⟨r, hr, H⟩ := slfb_local_pos (fun z => starRingEnd ℂ (V z)) p (fun z => -q z) z₀ R hR
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hV) (by simp [hV0])
      (by rw [slfb_det_conj V (hV.differentiable (by norm_num))]; linarith) hp hq.neg
      (by rw [hs]; exact neg_ne_zero.2 hpq)
    refine ⟨r, hr, fun ρ hρ => ?_⟩
    have := H ρ hρ
    rw [hs, Left.sign_neg] at this
    simpa [sign_neg h] using this
  · obtain ⟨r, hr, H⟩ := slfb_local_pos V p q z₀ R hR hV hV0 h hp hq hpq
    refine ⟨r, hr, fun ρ hρ => ?_⟩
    simpa [sign_pos h] using H ρ hρ

private theorem slfb_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0) (Z : Finset ℂ)
    (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) (hdet : ∀ z ∈ Z, charDet e z ≠ 0) :
    HasLoopWind (fun t => xiCoordC H (e (ccwLoop 1 t))
        (fderiv ℝ e (ccwLoop 1 t) (charField e (ccwLoop 1 t))))
      (∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
        ((SignType.sign (charDet e z) : SignType) : ℤ)) := by
  obtain ⟨heC, hρ1, hmaps, -, hinj⟩ := he
  have hHC : ContDiff ℝ 1 H := hH.1.of_le (by exact_mod_cast le_top)
  have he1 : ContDiff ℝ 1 e := heC.of_le (by exact_mod_cast le_top)
  set V := charField e with hVdef
  have hVc : ContDiff ℝ ∞ V := contDiff_charField e heC
  have hV1 : ContDiff ℝ 1 V := hVc.of_le (by exact_mod_cast le_top)
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  have hH1 : ∀ z ∈ ball (0 : ℂ) ρ, H (e z) = 1 := fun z hz => hmaps hz
  have htan : ∀ z ∈ ball (0 : ℂ) ρ, ∀ v, fderiv ℝ H (e z) (fderiv ℝ e z v) = 0 := by
    intro z hz v
    have hloc : (fun z => H (e z)) =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy => hH1 y hy
    have h1 : fderiv ℝ (fun z => H (e z)) z = 0 := by
      rw [hloc.fderiv_eq (𝕜 := ℝ)]; simp
    have h2 : fderiv ℝ (fun z => H (e z)) z = (fderiv ℝ H (e z)).comp (fderiv ℝ e z) :=
      fderiv_comp z ((hHC.differentiable (by simp)) _) ((he1.differentiable (by simp)) _)
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (h2.symm.trans h1)
    simpa using this
  have hdecv : ∀ z v, fderiv ℝ e z v = v.re • ds e z + v.im • dt e z := by
    intro z v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; rfl
  set χs : ℂ → ℂ := fun z => xiCoordC H (e z) (ds e z) with hχs
  set χt : ℂ → ℂ := fun z => xiCoordC H (e z) (dt e z) with hχt
  set G : ℂ → ℂ := fun z => xiCoordC H (e z) (fderiv ℝ e z (V z)) with hG
  have hF : ∀ z, G z = ((V z).re : ℂ) * χs z + ((V z).im : ℂ) * χt z := by
    intro z; simp only [hG, hχs, hχt]; rw [hdecv, slfb_xiCoordC_lin]
  -- a vector of `ξ` tangent to the disk with zero coordinates is zero
  have hker : ∀ z ∈ ball (0 : ℂ) ρ, ∀ v, liouville (e z) (fderiv ℝ e z v) = 0 →
      xiCoordC H (e z) (fderiv ℝ e z v) = 0 → v = 0 := by
    intro z hz v h1 h2
    have := eq_xiCoordC_smul_xiFrame H hH (hH1 z hz) ⟨h1, htan z hz v⟩
    rw [h2] at this
    simp at this
    exact hinj z hz (this.trans (map_zero _).symm)
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ ↑Z, G z ≠ 0 := by
    intro z hz h
    refine hz.2 ((hZ z hz.1).1 (hker z (hsub hz.1) (V z) ?_ h))
    rw [hdecv, slfb_liouville_lin]
    simp only [hVdef, charField]
    ring
  have hdsc : Continuous (fun z => ds e z) := by
    simp only [ds]
    exact (heC.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdtc : Continuous (fun z => dt e z) := by
    simp only [dt]
    exact (heC.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGc : ContinuousOn G (closedBall (0 : ℂ) 1 \ ↑Z) := by
    intro z hz
    exact (continuousAt_xiCoordC H hH heC.continuous.continuousAt
      (((heC.continuous_fderiv (by simp)).clm_apply hVc.continuous).continuousAt)
      (hH1 z (hsub hz.1))).continuousWithinAt
  have hball : ∀ z ∈ Z, z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rcases (mem_closedBall.1 (hZ' hz)).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd ((hZ z (hZ' hz)).2 hz) (hbd z (mem_sphere.2 h))
  have key := hasLoopWind_ccwLoop_eq_sum G Z 0 1 one_pos hball hGc hG0
    (fun z => ((SignType.sign (charTrace e z) : SignType) : ℤ) *
        ((SignType.sign (charDet e z) : SignType) : ℤ)) (by
      intro z₀ hz₀
      have hz₀ρ : z₀ ∈ ball (0 : ℂ) ρ := hsub (hZ' hz₀)
      obtain ⟨R, hR, hRb⟩ := Metric.isOpen_ball.mem_nhds hz₀ρ |> Metric.mem_nhds_iff.1
      have hV0 : V z₀ = 0 := (hZ z₀ (hZ' hz₀)).2 hz₀
      have hlt : liouville (e z₀) (dt e z₀) = 0 := by
        have := congrArg Complex.re hV0; simpa [hVdef, charField] using this
      have hls : liouville (e z₀) (ds e z₀) = 0 := by
        have := congrArg Complex.im hV0; simpa [hVdef, charField] using this
      have htr : (starRingEnd ℂ (χs z₀) * χt z₀).im = charTrace e z₀ := by
        simp only [hχs, hχt]
        rw [im_conj_xiCoordC_mul H hH (hH1 z₀ hz₀ρ) ⟨hls, htan z₀ hz₀ρ 1⟩
          ⟨hlt, htan z₀ hz₀ρ Complex.I⟩, ← charField_div_eq_omega0 e heC z₀, ← slfb_trace_eq]
        rfl
      have hker' : ∀ v : ℂ, (v.re : ℂ) * χs z₀ + (v.im : ℂ) * χt z₀ = 0 → v = 0 := by
        intro v hv
        refine hker z₀ hz₀ρ v ?_ ?_
        · rw [hdecv, slfb_liouville_lin, hls, hlt]; ring
        · rw [hdecv, slfb_xiCoordC_lin]; exact hv
      have hne : (starRingEnd ℂ (χs z₀) * χt z₀).im ≠ 0 := by
        intro h
        have hs0 : χs z₀ ≠ 0 := by
          intro h1
          have := hker' 1 (by simp [h1])
          exact one_ne_zero this
        have hre : starRingEnd ℂ (χs z₀) * χt z₀ = ((starRingEnd ℂ (χs z₀) * χt z₀).re : ℂ) :=
          Complex.ext (by simp) (by simpa using h)
        have hn : starRingEnd ℂ (χs z₀) * χs z₀ = ((Complex.normSq (χs z₀) : ℝ) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj _
        have := hker' ⟨-(starRingEnd ℂ (χs z₀) * χt z₀).re, Complex.normSq (χs z₀)⟩ (by
          show ((-(starRingEnd ℂ (χs z₀) * χt z₀).re : ℝ) : ℂ) * χs z₀ +
            ((Complex.normSq (χs z₀) : ℝ) : ℂ) * χt z₀ = 0
          rw [Complex.ofReal_neg, ← hre, ← hn]; ring)
        have h3 := congrArg Complex.im this
        exact hs0 (Complex.normSq_eq_zero.1 (by simpa using h3))
      obtain ⟨r, hr, hloc⟩ := slfb_local V χs χt z₀ R hR hV1 hV0 (hdet z₀ hz₀)
        (fun z hz => (continuousAt_xiCoordC H hH heC.continuous.continuousAt hdsc.continuousAt
          (hH1 z (hRb hz))).continuousWithinAt)
        (fun z hz => (continuousAt_xiCoordC H hH heC.continuous.continuousAt hdtc.continuousAt
          (hH1 z (hRb hz))).continuousWithinAt) hne
      refine ⟨r, hr, fun ρ' hρ' => ?_⟩
      have := hloc ρ' hρ'
      rw [htr] at this
      simp only [← hF] at this
      exact this)
  simpa only [zero_add] using key

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0) (Z : Finset ℂ)
    (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) (hdet : ∀ z ∈ Z, charDet e z ≠ 0) :
    HasLoopWind (fun t => xiCoordC H (e (ccwLoop 1 t))
        (fderiv ℝ e (ccwLoop 1 t) (charField e (ccwLoop 1 t))))
      (∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
        ((SignType.sign (charDet e z) : SignType) : ℤ)) :=
  slfb_main H hH e ρ he hbd Z hZ' hZ hdet

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `e` be an embedded disk in `S` whose characteristic field `V` has no zero on the unit circle and only
nondegenerate zeros, the points of `Z`, in the closed unit disk. Along the unit circle the characteristic direction
`De(z) V(z)`, read in the global frame of `ξ`, has winding number `∑ sign(tr DV) sign(det DV)`, the sum over `Z`. -/
theorem hasLoopWind_xiCoordC_charField_eq_sum (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, charField e z ≠ 0) (Z : Finset ℂ)
    (hZ' : (Z : Set ℂ) ⊆ closedBall 0 1)
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, charField e z = 0 ↔ z ∈ Z) (hdet : ∀ z ∈ Z, charDet e z ≠ 0) :
    HasLoopWind (fun t => xiCoordC H (e (ccwLoop 1 t))
        (fderiv ℝ e (ccwLoop 1 t) (charField e (ccwLoop 1 t))))
      (∑ z ∈ Z, ((SignType.sign (charTrace e z) : SignType) : ℤ) *
        ((SignType.sign (charDet e z) : SignType) : ℤ)) := by
  first
  | exact _root_.solution H hH e ρ he hbd Z hZ' hZ hdet
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
