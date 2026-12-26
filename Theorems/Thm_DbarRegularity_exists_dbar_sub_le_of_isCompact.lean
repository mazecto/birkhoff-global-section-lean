import Definitions.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.Thm_DbarRegularity_eLpNorm_iteratedFDeriv_succ_le_dbar
import Theorems.Thm_JHolomorphic_contDiff_integral_inv_sub_smul
import Theorems.Thm_JHolomorphic_norm_integral_inv_sub_smul_le
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

section




/-! # Local solutions of the `∂̄`-equation up to an `L^p`-bounded error -/

namespace DbarRegularity

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace PCE

/-- `ℂ` as a one-dimensional Euclidean space. -/
private def iot (c : ℂ) : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) c

private lemma iot_add (a b : ℂ) : iot (a + b) = iot a + iot b := by
  ext i; fin_cases i; simp [iot]

private lemma iot_smul (a b : ℂ) : iot (a • b) = a • iot b := by
  ext i; fin_cases i; simp [iot]

private lemma iot_rsmul (a : ℝ) (b : ℂ) : iot (a • b) = a • iot b := by
  ext i; fin_cases i; simp [iot]

private lemma norm_iot (c : ℂ) : ‖iot c‖ = ‖c‖ := by simp [iot]

private def iotR : ℂ →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) :=
  { toFun := iot
    map_add' := iot_add
    map_smul' := iot_rsmul
    norm_map' := norm_iot }

private lemma dbar_iot {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : dbar (iot ∘ φ) = iot ∘ dbar φ := by
  ext1 z
  have h : HasFDerivAt (iot ∘ φ) (iotR.toContinuousLinearMap.comp (fderiv ℝ φ z)) z :=
    iotR.toContinuousLinearMap.hasFDerivAt.comp z
      ((hφ.differentiable (by simp)) z).hasFDerivAt
  unfold dbar
  rw [h.fderiv]
  simp only [Function.comp_apply, iot_add, iot_smul]
  rfl

private lemma contDiff_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dbar φ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).add ((h.clm_apply contDiff_const).const_smul Complex.I)

private lemma eLpNorm_iot (j : ℕ) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ j (iot ∘ φ)) p volume = eLpNorm (iteratedFDeriv ℝ j φ) p volume := by
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun z => ?_)
  exact iotR.norm_iteratedFDeriv_comp_left (hφ.contDiffAt) (by exact_mod_cast le_top)

private lemma eLpNorm_fderiv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] (φ : E → F) (p : ℝ≥0∞)
    (μ : Measure E) : eLpNorm (iteratedFDeriv ℝ 1 φ) p μ = eLpNorm (fderiv ℝ φ) p μ :=
  eLpNorm_congr_norm_ae (ae_of_all _ fun _ => norm_iteratedFDeriv_one _)

/-- The global estimates of orders one and two. -/
private lemma exists_est (p : ℝ) (hp : 1 < p) : ∃ A : ℝ≥0, ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
      eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume ≤
        A * eLpNorm (dbar φ) (ENNReal.ofReal p) volume ∧
      eLpNorm (iteratedFDeriv ℝ 2 φ) (ENNReal.ofReal p) volume ≤
        A * eLpNorm (fderiv ℝ (dbar φ)) (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA⟩ := eLpNorm_iteratedFDeriv_succ_le_dbar 1 p hp
  refine ⟨2 * A, fun φ hφ hc => ?_⟩
  have hi : ContDiff ℝ ∞ (iot ∘ φ) := iotR.contDiff.comp hφ
  have hic : HasCompactSupport (iot ∘ φ) := hc.comp_left (by simp [iot])
  have h0 := hA 0 _ hi hic
  have h1 := hA 1 _ hi hic
  rw [dbar_iot hφ] at h0 h1
  rw [eLpNorm_iot _ hφ, eLpNorm_iot _ (contDiff_dbar hφ)] at h0 h1
  rw [eLpNorm_fderiv_eq] at h1
  constructor
  · rw [← eLpNorm_fderiv_eq]
    refine h0.trans ?_
    have : eLpNorm (iteratedFDeriv ℝ 0 (dbar φ)) (ENNReal.ofReal p) volume =
        eLpNorm (dbar φ) (ENNReal.ofReal p) volume :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun _ => norm_iteratedFDeriv_zero)
    rw [this]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
    rw [pow_zero, one_mul]
    exact le_mul_of_one_le_left zero_le one_le_two
  · simpa using h1

private lemma eLpNorm_le_of_support {F : Type*} [NormedAddCommGroup F] {S : Set ℂ} {f : ℂ → F} {c : ℝ}
    {p : ℝ≥0∞} (h0 : ∀ z, z ∉ S → f z = 0) (hb : ∀ z ∈ S, ‖f z‖ ≤ c) (hS : MeasurableSet S) :
    eLpNorm f p volume ≤ volume S ^ p.toReal⁻¹ * ENNReal.ofReal c := by
  have hs : Function.support f ⊆ S := fun z hz => by_contra fun h => hz (h0 z h)
  rw [← eLpNorm_restrict_eq_of_support_subset hs]
  refine (eLpNorm_le_of_ae_bound ((ae_restrict_mem hS).mono hb)).trans ?_
  rw [Measure.restrict_apply_univ]

private lemma exists_cutoff {K V : Set ℂ} (hK : IsCompact K) (hV : IsCompact V) (h : K ⊆ interior V) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ z in 𝓝ˢ K, χ z = 1) ∧ (∀ z ∉ V, χ z = 0) ∧
      ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ ℂ) hK.isClosed h
  exact ⟨f, f.contMDiff.contDiff, h1, h2, h3⟩

/-- `∂̄` of a real cutoff. -/
private def dc (χ : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ χ z 1 : ℂ) + Complex.I * (fderiv ℝ χ z Complex.I : ℂ)

private lemma contDiff_dc {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (dc χ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  exact (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)))

private lemma dbar_smul {χ : ℂ → ℝ} {u : ℂ → ℂ} {z : ℂ} (hχ : DifferentiableAt ℝ χ z)
    (hu : DifferentiableAt ℝ u z) :
    dbar (fun y => χ y • u y) z = χ z • dbar u z + dc χ z * u z := by
  unfold dbar dc
  rw [fderiv_fun_smul hχ hu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul]
  ring

private lemma ofReal_mul_toReal {c : ℝ} (hc : 0 ≤ c) {N : ℝ≥0∞} (hN : N ≠ ⊤) :
    ENNReal.ofReal (c * N.toReal) = ENNReal.ofReal c * N := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hN]

end PCE

open PCE in
private theorem exists_dbar_sub_le_of_isCompact_aux (K U : Set ℂ) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
        eLpNorm φ (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (iteratedFDeriv ℝ 2 φ) (ENNReal.ofReal p) volume ≤
          C * (eLpNorm f (ENNReal.ofReal p) volume +
            eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume) ∧
        eLpNorm (fun z => dbar φ z - f z) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ (fun z => dbar φ z - f z)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, hK₁₂, hK₂U⟩ := exists_compact_between hK₁ hU hK₁U
  obtain ⟨χ₁, hχ₁, h1₁, h0₁, h01₁⟩ := exists_cutoff hK hK₁ hKK₁
  obtain ⟨χ₂, hχ₂, h1₂, h0₂, h01₂⟩ := exists_cutoff hK₁ hK₂ hK₁₂
  obtain ⟨R, hR, hKR⟩ : ∃ R : ℝ, 0 < R ∧ K₂ ⊆ ball 0 R := by
    obtain ⟨r, hr⟩ := hK₂.isBounded.subset_ball 0
    exact ⟨max r 1, by positivity, hr.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨A, hA⟩ := exists_est p (by linarith)
  obtain ⟨C₀, hC₀, hT⟩ := JHolomorphic.norm_integral_inv_sub_smul_le (E := ℂ) p R hp hR
  set q := ENNReal.ofReal p with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact ENNReal.one_le_ofReal.2 (by linarith)
  have hK₁₂' : K₁ ⊆ K₂ := hK₁₂.trans interior_subset
  -- bounds for the cutoffs
  have hdc0 : ∀ {χ : ℂ → ℝ} {V : Set ℂ}, IsCompact V → (∀ z ∉ V, χ z = 0) →
      ∀ z ∉ V, dc χ z = 0 := fun {χ V} hV h z hz => by
    have : χ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hV.isClosed.isOpen_compl.mem_nhds hz] with y hy using h y hy
    simp [dc, this.fderiv_eq]
  obtain ⟨M₁, hM₁⟩ := hK₁.exists_bound_of_continuousOn (contDiff_dc hχ₁).continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK₂.exists_bound_of_continuousOn (contDiff_dc hχ₂).continuous.continuousOn
  obtain ⟨M₃, hM₃⟩ := hK₁.exists_bound_of_continuousOn
    ((contDiff_dc hχ₁).continuous_fderiv (by simp)).continuousOn
  obtain ⟨M, hM0, hMa, hMb, hMc⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ z ∈ K₁, ‖dc χ₁ z‖ ≤ M) ∧
      (∀ z ∈ K₂, ‖dc χ₂ z‖ ≤ M) ∧ ∀ z ∈ K₁, ‖fderiv ℝ (dc χ₁) z‖ ≤ M :=
    ⟨|M₁| + |M₂| + |M₃|, by positivity,
      fun z hz => (hM₁ z hz).trans (by linarith [le_abs_self M₁, abs_nonneg M₂, abs_nonneg M₃]),
      fun z hz => (hM₂ z hz).trans (by linarith [le_abs_self M₂, abs_nonneg M₁, abs_nonneg M₃]),
      fun z hz => (hM₃ z hz).trans (by linarith [le_abs_self M₃, abs_nonneg M₂, abs_nonneg M₁])⟩
  -- the constant for functions bounded by a multiple of `u` on `K₂`
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D : ℝ≥0∞) =
      volume K₂ ^ q.toReal⁻¹ * ENNReal.ofReal ((1 + M) * C₀) := by
    refine ⟨(volume K₂ ^ q.toReal⁻¹ * ENNReal.ofReal ((1 + M) * C₀)).toNNReal, ENNReal.coe_toNNReal ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₂.measure_lt_top.ne)
      ENNReal.ofReal_ne_top
  obtain ⟨Mn, hMn⟩ : ∃ Mn : ℝ≥0, (Mn : ℝ) = M := ⟨⟨M, hM0⟩, rfl⟩
  -- the constants
  let c₁ : ℝ≥0 := A * (1 + D)
  let c₅ : ℝ≥0 := Mn * c₁ + D
  let c₃ : ℝ≥0 := A * (1 + c₅)
  refine ⟨D + c₁ + c₃ + c₅, fun f hf hfK => ?_⟩
  set N := eLpNorm f q volume with hN
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hfK
  have hfm : MemLp f q volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hNt : N ≠ ⊤ := hfm.eLpNorm_ne_top
  have hKsub : K ⊆ K₁ := hKK₁.trans interior_subset
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ, u = fun z => ((2 * Real.pi : ℂ)⁻¹) • ∫ ζ, (z - ζ)⁻¹ • f ζ :=
    ⟨_, rfl⟩
  obtain ⟨hTs, hTd⟩ := JHolomorphic.contDiff_integral_inv_sub_smul f hf hfc
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hus : ContDiff ℝ ∞ u := by rw [hu]; exact hTs.const_smul _
  have hud : ∀ z, dbar u z = f z := fun z => by
    have h : HasFDerivAt u (((2 * Real.pi : ℂ)⁻¹) •
        fderiv ℝ (fun z => ∫ ζ, (z - ζ)⁻¹ • f ζ) z) z := by
      rw [hu]
      exact ((hTs.differentiable (by simp)) z).hasFDerivAt.const_smul ((2 * Real.pi : ℂ)⁻¹)
    unfold dbar
    rw [h.fderiv]
    have := hTd z
    simp only [ContinuousLinearMap.smul_apply]
    rw [smul_comm Complex.I, ← smul_add, this, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  have hub : ∀ z ∈ K₂, ‖u z‖ ≤ C₀ * N.toReal := fun z hz => by
    have h1 := (hT f hfm ((subset_tsupport f).trans (hfK.trans (hKsub.trans (hK₁₂'.trans hKR)))) z
      (hKR hz)).2
    rw [hu]
    simp only [norm_smul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h1
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  -- the generic bound
  have hgen : ∀ {F : Type} [NormedAddCommGroup F] (g : ℂ → F), (∀ z, z ∉ K₂ → g z = 0) →
      (∀ z ∈ K₂, ‖g z‖ ≤ (1 + M) * ‖u z‖) → eLpNorm g q volume ≤ D * N := by
    intro F _ g hg0 hg
    refine (eLpNorm_le_of_support (c := (1 + M) * C₀ * N.toReal) hg0 (fun z hz => (hg z hz).trans ?_)
      hK₂.measurableSet).trans ?_
    · rw [mul_assoc]; gcongr; exact hub z hz
    · rw [ofReal_mul_toReal (by positivity) hNt, ← mul_assoc, ← hD]
  have hone : ∀ {χ : ℂ → ℝ}, (∀ z ∈ K, χ z = 1) → ∀ z, χ z • f z = f z := fun {χ} h z => by
    by_cases hz : z ∈ K
    · rw [h z hz, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hfK h'), smul_zero]
  have h1K₁ : ∀ z ∈ K, χ₁ z = 1 := fun z hz => h1₁.self_of_nhdsSet z hz
  have h1K₂ : ∀ z ∈ K₁, χ₂ z = 1 := fun z hz => h1₂.self_of_nhdsSet z hz
  -- the functions `χᵢ u`
  have hdb : ∀ {χ : ℂ → ℝ}, ContDiff ℝ ∞ χ → (∀ z ∈ K, χ z = 1) → ∀ z,
      dbar (fun y => χ y • u y) z = f z + dc χ z * u z := fun {χ} hχ h z => by
    rw [dbar_smul (hχ.differentiable (by simp) z) (hus.differentiable (by simp) z), hud, hone h]
  have hcs : ∀ {χ : ℂ → ℝ} {V : Set ℂ}, IsCompact V → (∀ z ∉ V, χ z = 0) →
      HasCompactSupport (fun y => χ y • u y) ∧ tsupport (fun y => χ y • u y) ⊆ V :=
    fun {χ V} hV h =>
      ⟨HasCompactSupport.intro hV fun z hz => by rw [h z hz, zero_smul],
        closure_minimal (fun z hz => by_contra fun h' => hz (by simp [h z h'])) hV.isClosed⟩
  have hD1 : ∀ {χ : ℂ → ℝ}, ContDiff ℝ ∞ χ → (∀ z ∈ K, χ z = 1) → (∀ z ∉ K₂, χ z = 0) →
      (∀ z ∈ K₂, ‖dc χ z‖ ≤ M) →
      eLpNorm (fderiv ℝ (fun y => χ y • u y)) q volume ≤ c₁ * N := by
    intro χ hχ h1 h0 hb
    refine (hA (fun y => χ y • u y) (hχ.smul hus) (hcs hK₂ h0).1).1.trans ?_
    have e : dbar (fun y => χ y • u y) = f + fun z => dc χ z * u z := funext (hdb hχ h1)
    rw [e]
    have h2 : eLpNorm (fun z => dc χ z * u z) q volume ≤ D * N := by
      refine hgen _ (fun z hz => by rw [hdc0 hK₂ h0 z hz, zero_mul]) fun z hz => ?_
      rw [norm_mul]
      gcongr
      linarith [hb z hz]
    calc _ ≤ (A : ℝ≥0∞) * (N + D * N) := by
          gcongr
          exact (eLpNorm_add_le hf.continuous.aestronglyMeasurable
            ((contDiff_dc hχ).continuous.mul hus.continuous).aestronglyMeasurable hq1).trans
              (add_le_add le_rfl h2)
      _ = c₁ * N := by simp only [c₁]; push_cast; ring
  have h0₁' : ∀ z ∉ K₂, χ₁ z = 0 := fun z hz => h0₁ z fun h => hz (hK₁₂' h)
  have hMa' : ∀ z ∈ K₂, ‖dc χ₁ z‖ ≤ M := fun z hz => by
    by_cases h : z ∈ K₁
    · exact hMa z h
    · rw [hdc0 hK₁ h0₁ z h, norm_zero]; exact hM0
  have hD₁ := hD1 hχ₁ h1K₁ h0₁' hMa'
  have hD₂ := hD1 hχ₂ (fun z hz => h1K₂ z (hKsub hz)) h0₂ hMb
  -- the error
  have herr : (fun z => dbar (fun y => χ₁ y • u y) z - f z) = fun z => dc χ₁ z * u z := by
    ext1 z; rw [hdb hχ₁ h1K₁]; ring
  have hb1 : eLpNorm (fun z => dc χ₁ z * u z) q volume ≤ D * N := by
    refine hgen _ (fun z hz => by rw [hdc0 hK₂ h0₁' z hz, zero_mul]) fun z hz => ?_
    rw [norm_mul]
    gcongr
    linarith [hMa' z hz]
  have hes : ContDiff ℝ ∞ fun z => dc χ₁ z * u z := (contDiff_dc hχ₁).mul hus
  have hb2 : eLpNorm (fderiv ℝ fun z => dc χ₁ z * u z) q volume ≤ c₅ * N := by
    have hpt : ∀ z, ‖fderiv ℝ (fun z => dc χ₁ z * u z) z‖ ≤
        ‖M * ‖fderiv ℝ (fun y => χ₂ y • u y) z‖ + K₂.indicator (fun z => M * ‖u z‖) z‖ := by
      intro z
      have hnn : 0 ≤ K₂.indicator (fun z => M * ‖u z‖) z :=
        indicator_nonneg (fun _ _ => by positivity) _
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hz : z ∈ K₁
      · have e1 : fderiv ℝ (fun y => χ₂ y • u y) z = fderiv ℝ u z := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [(eventually_nhdsSet_iff_forall.1 h1₂) z hz] with y hy
          rw [hy, one_smul]
        rw [e1, indicator_of_mem (hK₁₂' hz),
          fderiv_fun_mul ((contDiff_dc hχ₁).differentiable (by simp) z)
            (hus.differentiable (by simp) z)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, mul_comm ‖u z‖]
        gcongr
        · exact hMa z hz
        · exact hMc z hz
      · have : (fun z => dc χ₁ z * u z) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds hz] with y hy
          rw [hdc0 hK₁ h0₁ y hy, zero_mul]
        rw [this.fderiv_eq]
        simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
        positivity
    refine (eLpNorm_mono hpt).trans ?_
    have m1 : AEStronglyMeasurable (fun z => M * ‖fderiv ℝ (fun y => χ₂ y • u y) z‖) volume :=
      (continuous_const.mul ((hχ₂.smul hus).continuous_fderiv (by simp)).norm).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (K₂.indicator fun z => M * ‖u z‖) volume :=
      (continuous_const.mul hus.continuous.norm).aestronglyMeasurable.indicator hK₂.measurableSet
    refine (eLpNorm_add_le m1 m2 hq1).trans ?_
    have e1 : eLpNorm (fun z => M * ‖fderiv ℝ (fun y => χ₂ y • u y) z‖) q volume ≤
        Mn * (c₁ * N) := by
      have : (fun z => M * ‖fderiv ℝ (fun y => χ₂ y • u y) z‖) =
          M • fun z => ‖fderiv ℝ (fun y => χ₂ y • u y) z‖ := rfl
      rw [this, eLpNorm_const_smul, eLpNorm_norm]
      refine mul_le_mul' (le_of_eq ?_) hD₂
      rw [← hMn]; simp
    have e2 : eLpNorm (K₂.indicator fun z => M * ‖u z‖) q volume ≤ D * N := by
      refine hgen _ (fun z hz => indicator_of_notMem hz _) fun z hz => ?_
      rw [indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
      gcongr
      linarith
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    simp only [c₅]; push_cast; ring
  have hmono : ∀ {c : ℝ≥0} {X : ℝ≥0∞}, c ≤ D + c₁ + c₃ + c₅ →
      (c : ℝ≥0∞) * X ≤ ((D + c₁ + c₃ + c₅ : ℝ≥0) : ℝ≥0∞) * X := fun h => by gcongr
  refine ⟨fun y => χ₁ y • u y, hχ₁.smul hus, (hcs hK₁ h0₁).1, (hcs hK₁ h0₁).2.trans hK₁U,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (hgen _ (fun z hz => by rw [h0₁' z hz, zero_smul]) fun z hz => ?_).trans (hmono ?_)
    · rw [norm_smul, Real.norm_of_nonneg (h01₁ z).1]
      gcongr
      linarith [(h01₁ z).2]
    · rw [add_assoc, add_assoc]; exact le_self_add
  · refine hD₁.trans (hmono ?_)
    calc c₁ ≤ D + c₁ := le_add_self
      _ ≤ _ := by rw [add_assoc (D + c₁)]; exact le_self_add
  · refine (hA (fun y => χ₁ y • u y) (hχ₁.smul hus) (hcs hK₁ h0₁).1).2.trans ?_
    have e : dbar (fun y => χ₁ y • u y) = fun z => f z + dc χ₁ z * u z := funext (hdb hχ₁ h1K₁)
    have e' : fderiv ℝ (fun z => f z + dc χ₁ z * u z) =
        fderiv ℝ f + fderiv ℝ fun z => dc χ₁ z * u z := by
      ext1 z
      exact fderiv_fun_add (hf.differentiable (by simp) z) (hes.differentiable (by simp) z)
    rw [e, e']
    have hsum := eLpNorm_add_le (p := q) (μ := volume)
      (hf.continuous_fderiv (by simp)).aestronglyMeasurable
      (hes.continuous_fderiv (by simp)).aestronglyMeasurable hq1
    set N' := eLpNorm (fderiv ℝ f) q volume
    calc _ ≤ (A : ℝ≥0∞) * (N' + c₅ * N) := by
          gcongr; exact hsum.trans (add_le_add le_rfl hb2)
      _ ≤ (A : ℝ≥0∞) * ((1 + c₅) * (N + N')) := by
          gcongr
          calc N' + c₅ * N ≤ (N + N') + c₅ * (N + N') := by
                gcongr
                · exact le_add_self
                · exact le_self_add
            _ = _ := by ring
      _ = c₃ * (N + N') := by simp only [c₃]; push_cast; ring
      _ ≤ _ := hmono (by
          calc c₃ ≤ D + c₁ + c₃ := le_add_self
            _ ≤ _ := le_self_add)
  · rw [herr]
    refine hb1.trans (hmono ?_)
    rw [add_assoc, add_assoc]; exact le_self_add
  · rw [herr]
    exact hb2.trans (hmono le_add_self)

end

end DbarRegularity

open DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

private theorem solution (K U : Set ℂ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
        eLpNorm φ (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (iteratedFDeriv ℝ 2 φ) (ENNReal.ofReal p) volume ≤
          C * (eLpNorm f (ENNReal.ofReal p) volume +
            eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume) ∧
        eLpNorm (fun z => dbar φ z - f z) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ (fun z => dbar φ z - f z)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume :=
  exists_dbar_sub_le_of_isCompact_aux K U hK hU hKU p hp

end

namespace DbarRegularity

open MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

/-- **Local solutions of the `∂̄`-equation up to an `L^p`-bounded error.** Let `K ⊆ U ⊆ ℂ` with `K` compact
and `U` open, and `2 < p < ∞`. There is `C` such that every smooth `f : ℂ → ℂ` supported in `K` admits a
smooth `φ` with compact support in `U` such that `‖φ‖_p, ‖Dφ‖_p ≤ C ‖f‖_p`,
`‖D²φ‖_p ≤ C (‖f‖_p + ‖Df‖_p)`, and `r = ∂̄φ - f` satisfies `‖r‖_p, ‖Dr‖_p ≤ C ‖f‖_p`. Here
`∂̄ = ∂ₛ + i ∂ₜ`. -/
theorem exists_dbar_sub_le_of_isCompact (K U : Set ℂ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
        eLpNorm φ (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (iteratedFDeriv ℝ 2 φ) (ENNReal.ofReal p) volume ≤
          C * (eLpNorm f (ENNReal.ofReal p) volume +
            eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume) ∧
        eLpNorm (fun z => dbar φ z - f z) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume ∧
        eLpNorm (fderiv ℝ (fun z => dbar φ z - f z)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume := by
  first
  | exact _root_.solution K U hK hU hKU p hp
  | (apply _root_.solution <;> assumption)

end DbarRegularity
