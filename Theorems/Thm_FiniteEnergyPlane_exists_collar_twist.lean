import Mathlib
import Definitions.Def_FiniteEnergyPlane_DiskFoliation

section




namespace FiniteEnergyPlane

section TNBC

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- The cut-off: `1` for `t ≤ 1/2`, `0` for `t ≥ 1`. -/
private noncomputable def tnbX (t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * t)

private theorem tnbX_smooth : ContDiff ℝ ∞ tnbX :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem tnbX_one {t : ℝ} (h : t ≤ 1 / 2) : tnbX t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem tnbX_zero {t : ℝ} (h : 1 ≤ t) : tnbX t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The direction `z / ‖z‖`. -/
private noncomputable def tnbU (z : ℂ) : ℂ := ‖z‖⁻¹ • z

private theorem tnbU_norm {z : ℂ} (h : z ≠ 0) : ‖tnbU z‖ = 1 := by
  rw [tnbU, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

private theorem tnbU_smul (z : ℂ) : ‖z‖ • tnbU z = z := by
  by_cases h : z = 0
  · simp [h]
  · rw [tnbU, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

private theorem tnbU_of_smul {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) : tnbU (r • u) = u := by
  rw [tnbU, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne',
    one_smul]

private theorem tnb_norm_smooth {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z :=
  contDiffAt_norm ℝ h

private theorem tnbU_smooth {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ tnbU z :=
  ((tnb_norm_smooth h).inv (norm_ne_zero_iff.2 h)).smul contDiffAt_id

/-- `Γ(y, w) = y e^{i X(y²) Θ(w)}`. -/
private noncomputable def tnbG (Θ : ℂ → ℝ) (p : ℝ × ℂ) : ℂ :=
  (p.1 : ℂ) * Complex.exp (((tnbX (p.1 ^ 2) * Θ p.2 : ℝ) : ℂ) * Complex.I)

private theorem tnbG_smooth (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) : ContDiff ℝ ∞ (tnbG Θ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => tnbX (p.1 ^ 2) * Θ p.2 :=
    (tnbX_smooth.comp (contDiff_fst.pow 2)).mul (hΘ.comp contDiff_snd)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp)

/-- The rotated normal coordinate. -/
private noncomputable def tnbP (Θ : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℂ :=
  ε • tnbG Θ (ε⁻¹ * (1 - ‖z‖), tnbU z)

private theorem tnbP_eq (Θ : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) : tnbP Θ ε z =
    ((1 - ‖z‖ : ℝ) : ℂ) *
      Complex.exp (((tnbX ((ε⁻¹ * (1 - ‖z‖)) ^ 2) * Θ (tnbU z) : ℝ) : ℂ) * Complex.I) := by
  rw [tnbP, tnbG, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

private theorem tnbP_norm (Θ : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) : ‖tnbP Θ ε z‖ = |1 - ‖z‖| := by
  rw [tnbP_eq Θ hε, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private theorem tnbP_far (Θ : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (h : ε ≤ |1 - ‖z‖|) :
    tnbP Θ ε z = ((1 - ‖z‖ : ℝ) : ℂ) := by
  have : 1 ≤ (ε⁻¹ * (1 - ‖z‖)) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hε)]
    have : 1 ≤ ε⁻¹ * |1 - ‖z‖| := by
      rw [inv_mul_eq_div, le_div_iff₀ hε, one_mul]; exact h
    nlinarith
  rw [tnbP_eq Θ hε, tnbX_zero this]; simp

private theorem tnbP_re_lt (Θ : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) {z : ℂ} (hz : z ≠ 0) :
    (tnbP Θ ε z).re < 1 := by
  by_cases h : ε ≤ |1 - ‖z‖|
  · rw [tnbP_far Θ hε h, Complex.ofReal_re]
    have := norm_pos_iff.2 hz; linarith
  · have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (tnbP Θ ε z))
    rw [tnbP_norm Θ hε] at h1
    push_neg at h; linarith

/-- The twist of a collar of the unit circle inside `ℂ × ℝ`. -/
private noncomputable def tnbK (Θ : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℂ × ℝ :=
  ((1 - (tnbP Θ ε z).re) • tnbU z, (tnbP Θ ε z).im)

/-- A left inverse of the twist. -/
private noncomputable def tnbL (Θ : ℂ → ℝ) (ε : ℝ) (q : ℂ × ℝ) : ℂ :=
  (1 - ((⟨1 - ‖q.1‖, q.2⟩ : ℂ) * Complex.exp (((-(tnbX (ε⁻¹ ^ 2 * ((1 - ‖q.1‖) ^ 2 + q.2 ^ 2)) *
    Θ (tnbU q.1)) : ℝ) : ℂ) * Complex.I)).re) • tnbU q.1

private theorem tnbK_far (Θ : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (h : ε ≤ |1 - ‖z‖|) :
    tnbK Θ ε z = (z, 0) := by
  rw [tnbK, tnbP_far Θ hε h]
  exact Prod.ext (by simpa using tnbU_smul z) (by simp)

private theorem tnbL_K (Θ : ℂ → ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (z : ℂ) :
    tnbL Θ ε (tnbK Θ ε z) = z := by
  by_cases hz : z = 0
  · rw [tnbK_far Θ hε (by rw [hz]; norm_num; linarith), hz]
    simp [tnbL, tnbU]
  have hr : 0 < 1 - (tnbP Θ ε z).re := by linarith [tnbP_re_lt Θ hε hε1 hz]
  have hu := tnbU_norm hz
  have h1 : tnbU (tnbK Θ ε z).1 = tnbU z := tnbU_of_smul hr hu
  have h2 : ‖(tnbK Θ ε z).1‖ = 1 - (tnbP Θ ε z).re := by
    rw [tnbK, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have h3 : (⟨1 - ‖(tnbK Θ ε z).1‖, (tnbK Θ ε z).2⟩ : ℂ) = tnbP Θ ε z := by
    rw [h2]; apply Complex.ext <;> simp [tnbK]
  have h4 : ε⁻¹ ^ 2 * ((1 - ‖(tnbK Θ ε z).1‖) ^ 2 + (tnbK Θ ε z).2 ^ 2) =
      (ε⁻¹ * (1 - ‖z‖)) ^ 2 := by
    have : (1 - ‖(tnbK Θ ε z).1‖) ^ 2 + (tnbK Θ ε z).2 ^ 2 = (1 - ‖z‖) ^ 2 := by
      rw [h2, ← sq_abs (1 - ‖z‖), ← tnbP_norm Θ hε z, Complex.sq_norm, Complex.normSq_apply]
      simp only [tnbK]; ring
    rw [this]; ring
  rw [tnbL, h3, h4, h1, tnbP_eq Θ hε, mul_assoc, ← Complex.exp_add]
  have : ∀ a : ℝ, (a : ℂ) * Complex.I + ((-a : ℝ) : ℂ) * Complex.I = 0 := fun a => by
    push_cast; ring
  rw [this, Complex.exp_zero, mul_one, Complex.ofReal_re]
  simpa using tnbU_smul z

private theorem tnbP_smooth (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (ε : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (tnbP Θ ε) z :=
  ContDiffAt.const_smul ε ((tnbG_smooth Θ hΘ).contDiffAt.comp z
    ((contDiffAt_const.mul (contDiffAt_const.sub (tnb_norm_smooth hz))).prodMk (tnbU_smooth hz)))

private theorem tnbK_smooth (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (ε : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (tnbK Θ ε) z := by
  have h := tnbP_smooth Θ hΘ ε hz
  exact ((contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp z h)).smul
    (tnbU_smooth hz)).prodMk (Complex.imCLM.contDiff.contDiffAt.comp z h)

private theorem tnbL_smooth (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) (ε : ℝ) {q : ℂ × ℝ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (tnbL Θ ε) q := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q :=
    (tnb_norm_smooth hq).comp q contDiffAt_fst
  have hu : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => tnbU q.1) q :=
    (tnbU_smooth hq).comp q contDiffAt_fst
  have hm : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => (⟨1 - ‖q.1‖, q.2⟩ : ℂ)) q :=
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt (x := (1 - ‖q.1‖, q.2))).comp q
      ((contDiffAt_const.sub hn).prodMk contDiffAt_snd)
  have ha : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => -(tnbX (ε⁻¹ ^ 2 * ((1 - ‖q.1‖) ^ 2 + q.2 ^ 2)) *
      Θ (tnbU q.1))) q :=
    ((tnbX_smooth.contDiffAt.comp q (contDiffAt_const.mul
      (((contDiffAt_const.sub hn).pow 2).add (contDiffAt_snd.pow 2)))).mul
      (hΘ.contDiffAt.comp q hu)).neg
  have he := (hm.mul (((Complex.ofRealCLM.contDiff.contDiffAt.comp q ha).mul
    (contDiffAt_const (c := Complex.I))).cexp))
  exact (contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp q he)).smul hu


end TNBC

section TNBC2

open Set Filter Topology Metric
open scoped ContDiff NNReal Real

/-- Along the circle the norm is constant and the direction turns. -/
private theorem tnb_angular {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fun z : ℂ => ‖z‖) z (Complex.I * z) = 0 ∧
      fderiv ℝ tnbU z (Complex.I * z) = Complex.I * tnbU z := by
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I) * z
  have h0 : γ 0 = z := by simp [γ]
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I)
    simpa using h1.cexp
  have hγ : HasDerivAt γ (Complex.I * z) 0 := he.mul_const z
  have hn : ∀ t, ‖γ t‖ = ‖z‖ := fun t => by
    simp only [γ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  constructor
  · have hd : HasFDerivAt (fun z : ℂ => ‖z‖) (fderiv ℝ (fun z : ℂ => ‖z‖) z) (γ 0) := by
      rw [h0]; exact ((tnb_norm_smooth hz).differentiableAt (by simp)).hasFDerivAt
    have h1 := hd.comp_hasDerivAt 0 hγ
    have h2 : (fun z : ℂ => ‖z‖) ∘ γ = fun _ => ‖z‖ := funext hn
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · have hd : HasFDerivAt tnbU (fderiv ℝ tnbU z) (γ 0) := by
      rw [h0]; exact ((tnbU_smooth hz).differentiableAt (by simp)).hasFDerivAt
    have h1 := hd.comp_hasDerivAt 0 hγ
    have h2 : tnbU ∘ γ = fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * tnbU z := by
      funext t
      simp only [Function.comp, tnbU, hn]
      simp only [γ, Complex.real_smul]; ring
    rw [h2] at h1
    exact h1.unique (he.mul_const _)

private theorem tnbP_fderiv (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0)
    (v : ℂ) : fderiv ℝ (tnbP Θ ε) z v =
      fderiv ℝ (tnbG Θ) (ε⁻¹ * (1 - ‖z‖), tnbU z)
        (-(fderiv ℝ (fun z : ℂ => ‖z‖) z v), ε • fderiv ℝ tnbU z v) := by
  have hn := ((tnb_norm_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hu := ((tnbU_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hg := ((tnbG_smooth Θ hΘ).differentiable (by simp) (ε⁻¹ * (1 - ‖z‖), tnbU z)).hasFDerivAt
  have h := (hg.comp z (((hn.const_sub 1).const_mul ε⁻¹).prodMk hu)).const_smul ε
  have h' : HasFDerivAt (tnbP Θ ε) _ z := h
  rw [h'.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [← map_smul]
  congr 1
  simp [hε.ne']

private theorem tnbK_fderiv (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) {ε : ℝ} {z : ℂ} (hz : z ≠ 0)
    (v : ℂ) : fderiv ℝ (tnbK Θ ε) z v =
      ((1 - (tnbP Θ ε z).re) • fderiv ℝ tnbU z v - (fderiv ℝ (tnbP Θ ε) z v).re • tnbU z,
        (fderiv ℝ (tnbP Θ ε) z v).im) := by
  have hu := ((tnbU_smooth hz).differentiableAt (by simp)).hasFDerivAt
  have hp := ((tnbP_smooth Θ hΘ ε hz).differentiableAt (by simp)).hasFDerivAt
  have h1 := (((Complex.reCLM.hasFDerivAt.comp z hp).const_sub 1).smul hu).prodMk
    (Complex.imCLM.hasFDerivAt.comp z hp)
  have h' : HasFDerivAt (tnbK Θ ε) _ z := h1
  rw [h'.fderiv]
  simp [sub_eq_add_neg]

/-- The twist maps of a collar of the unit circle. -/
private theorem tnbc_main (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 → ∃ κ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧
      (∀ z, Function.Injective (fderiv ℝ κ z)) ∧ (∀ z, ‖z‖ ≤ 1 - ε → κ z = (z, 0)) ∧
      (∀ z, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖κ z - (z, 0)‖ ≤ C * ε ∧ ‖fderiv ℝ κ z‖ ≤ C ∧
        ‖fderiv ℝ κ z (Complex.I * z) - (Complex.I * z, 0)‖ ≤ C * ε) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, |q| ≤ ε / 2 →
        κ ((1 - q) • u) = ((1 - q * Real.cos (Θ u)) • u, q * Real.sin (Θ u)) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
    ((tnbG_smooth Θ hΘ).continuous_fderiv (by simp)).continuousOn
  have hA : IsCompact {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
  have hA0 : ∀ z ∈ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, z ≠ 0 := by
    rintro z hz rfl
    have := hz.1; norm_num at this
  obtain ⟨N, hN⟩ := hA.exists_bound_of_continuousOn (f := fderiv ℝ tnbU) fun z hz =>
    (((tnbU_smooth (hA0 z hz)).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨L, hL⟩ := hA.exists_bound_of_continuousOn (f := fderiv ℝ fun z : ℂ => ‖z‖) fun z hz =>
    (((tnb_norm_smooth (hA0 z hz)).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    simp only [mem_setOf_eq, Complex.norm_real]; norm_num
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN _ hhalf)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ hhalf)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) (by simp))
  refine ⟨2 * N + M * (L + N) + M + 3, by positivity, fun ε hε hε1 => ?_⟩
  have hnear : ∀ z : ℂ, ‖z‖ < 1 - ε → tnbK Θ ε =ᶠ[𝓝 z] fun z => (z, 0) := by
    intro z hz
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact tnbK_far Θ hε (by rw [abs_of_nonneg] <;> · have : ‖w‖ < 1 - ε := hw; linarith)
  refine ⟨tnbK Θ ε, ?_, (show Function.LeftInverse (tnbL Θ ε) (tnbK Θ ε) from tnbL_K Θ hε hε1).injective, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · exact (contDiff_id.prodMk contDiff_const).contDiffAt.congr_of_eventuallyEq
        (hnear z (by rw [hz, norm_zero]; linarith))
    · exact tnbK_smooth Θ hΘ ε hz
  · intro z
    by_cases hz : z = 0
    · have h : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ)))
          ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℝ)) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ _)
      rw [(h.congr_of_eventuallyEq (hnear z (by rw [hz, norm_zero]; linarith))).fderiv]
      intro a b hab
      simpa using congrArg Prod.fst hab
    · have h1 := ((tnbK_smooth Θ hΘ ε hz).differentiableAt (by simp)).hasFDerivAt
      have hne : (tnbK Θ ε z).1 ≠ 0 := by
        have h0 : tnbU z ≠ 0 := by rw [← norm_ne_zero_iff, tnbU_norm hz]; exact one_ne_zero
        exact smul_ne_zero (by linarith [tnbP_re_lt Θ hε hε1 hz]) h0
      have h2 := ((tnbL_smooth Θ hΘ ε hne).differentiableAt (by simp)).hasFDerivAt
      have h3 := h2.comp z h1
      have e : tnbL Θ ε ∘ tnbK Θ ε = id := funext (tnbL_K Θ hε hε1)
      rw [e] at h3
      have h4 := h3.unique (hasFDerivAt_id z)
      intro a b hab
      have h5 := congrArg (fderiv ℝ (tnbL Θ ε) (tnbK Θ ε z)) hab
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h4] at h5
      exact h5
  · intro z hz
    exact tnbK_far Θ hε (by rw [abs_of_nonneg] <;> linarith)
  · intro z hz1 hz2
    have hzA : z ∈ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := ⟨by linarith, hz2⟩
    have hz : z ≠ 0 := hA0 z hzA
    have hu := tnbU_norm hz
    have habs : |1 - ‖z‖| ≤ ε := by rw [abs_of_nonneg] <;> linarith
    have hP : ‖tnbP Θ ε z‖ ≤ ε := by rw [tnbP_norm Θ hε]; exact habs
    have hre : |(tnbP Θ ε z).re| ≤ ε := (Complex.abs_re_le_norm _).trans hP
    have him : |(tnbP Θ ε z).im| ≤ ε := (Complex.abs_im_le_norm _).trans hP
    have hG : ‖fderiv ℝ (tnbG Θ) (ε⁻¹ * (1 - ‖z‖), tnbU z)‖ ≤ M := by
      refine hM _ ⟨abs_le.1 ?_, by simp [hu]⟩
      rw [abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div, div_le_one hε]
      exact habs
    have hzu : ‖tnbU z - z‖ ≤ ε := by
      have : tnbU z - z = (1 - ‖z‖) • tnbU z := by rw [sub_smul, one_smul, tnbU_smul]
      rw [this, norm_smul, hu, mul_one]; exact habs
    refine ⟨?_, ?_, ?_⟩
    · have e : tnbK Θ ε z - (z, 0) =
          (tnbU z - z - (tnbP Θ ε z).re • tnbU z, (tnbP Θ ε z).im) := by
        refine Prod.ext ?_ ?_
        · simp only [tnbK, Prod.fst_sub, sub_smul, one_smul]; ring
        · simp [tnbK]
      rw [e, Prod.norm_def]
      have h1 : ‖(tnbP Θ ε z).re • tnbU z‖ ≤ ε := by rw [norm_smul, hu, mul_one]; exact hre
      have h2 := norm_sub_le (tnbU z - z) ((tnbP Θ ε z).re • tnbU z)
      have h3 : 2 * ε ≤ (2 * N + M * (L + N) + M + 3) * ε :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hM0 (add_nonneg hL0 hN0)]) hε.le
      exact max_le (by simp only; linarith) (by simp only [Real.norm_eq_abs]; linarith)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv := norm_nonneg v
      have h1 : ‖fderiv ℝ tnbU z v‖ ≤ N * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ (hN z hzA) v
      have h2 : ‖fderiv ℝ (fun z : ℂ => ‖z‖) z v‖ ≤ L * ‖v‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (hL z hzA) v
      have h3 : ‖fderiv ℝ (tnbP Θ ε) z v‖ ≤ M * ((L + N) * ‖v‖) := by
        rw [tnbP_fderiv Θ hΘ hε hz]
        refine (ContinuousLinearMap.le_of_opNorm_le _ hG _).trans
          (mul_le_mul_of_nonneg_left ?_ hM0)
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · simp only [norm_neg]; nlinarith [mul_nonneg hN0 hv]
        · simp only [norm_smul, Real.norm_of_nonneg hε.le]
          nlinarith [mul_nonneg hL0 hv, norm_nonneg (fderiv ℝ tnbU z v)]
      have h4 := (Complex.abs_re_le_norm _).trans h3
      have h5 := (Complex.abs_im_le_norm _).trans h3
      rw [tnbK_fderiv Θ hΘ hz, Prod.norm_def]
      have h6 : ‖(1 - (tnbP Θ ε z).re) • fderiv ℝ tnbU z v‖ ≤ 2 * (N * ‖v‖) := by
        rw [norm_smul]
        refine mul_le_mul ?_ h1 (norm_nonneg _) (by norm_num)
        rw [Real.norm_eq_abs]
        have := abs_sub 1 (tnbP Θ ε z).re
        rw [abs_one] at this; linarith
      have h7 : ‖(fderiv ℝ (tnbP Θ ε) z v).re • tnbU z‖ ≤ M * ((L + N) * ‖v‖) := by
        rw [norm_smul, hu, mul_one]; exact h4
      have h8 := norm_sub_le ((1 - (tnbP Θ ε z).re) • fderiv ℝ tnbU z v)
        ((fderiv ℝ (tnbP Θ ε) z v).re • tnbU z)
      have h9 : 2 * (N * ‖v‖) + M * ((L + N) * ‖v‖) ≤
          (2 * N + M * (L + N) + M + 3) * ‖v‖ := by nlinarith [mul_nonneg hM0 hv]
      have h10 : 0 ≤ N * ‖v‖ := by positivity
      exact max_le (by simp only; linarith) (by simp only [Real.norm_eq_abs]; linarith)
    · obtain ⟨ha1, ha2⟩ := tnb_angular hz
      have h3 : ‖fderiv ℝ (tnbP Θ ε) z (Complex.I * z)‖ ≤ M * ε := by
        rw [tnbP_fderiv Θ hΘ hε hz, ha1, ha2]
        refine (ContinuousLinearMap.le_of_opNorm_le _ hG _).trans
          (mul_le_mul_of_nonneg_left ?_ hM0)
        rw [Prod.norm_def]
        refine max_le (by simp [hε.le]) ?_
        simp only [norm_smul, norm_mul, Complex.norm_I, one_mul, hu, mul_one]
        exact (Real.norm_of_nonneg hε.le).le
      have h4 := (Complex.abs_re_le_norm _).trans h3
      have h5 := (Complex.abs_im_le_norm _).trans h3
      rw [tnbK_fderiv Θ hΘ hz, ha2]
      have e : ((1 - (tnbP Θ ε z).re) • (Complex.I * tnbU z) -
            (fderiv ℝ (tnbP Θ ε) z (Complex.I * z)).re • tnbU z,
          (fderiv ℝ (tnbP Θ ε) z (Complex.I * z)).im) - (Complex.I * z, (0 : ℝ)) =
          (Complex.I * (tnbU z - z) - (tnbP Θ ε z).re • (Complex.I * tnbU z) -
            (fderiv ℝ (tnbP Θ ε) z (Complex.I * z)).re • tnbU z,
          (fderiv ℝ (tnbP Θ ε) z (Complex.I * z)).im) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sub, sub_smul, one_smul]; ring
        · simp
      rw [e, Prod.norm_def]
      have h6 : ‖Complex.I * (tnbU z - z)‖ ≤ ε := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact hzu
      have h7 : ‖(tnbP Θ ε z).re • (Complex.I * tnbU z)‖ ≤ ε := by
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, hu, mul_one]; exact hre
      have h8 : ‖(fderiv ℝ (tnbP Θ ε) z (Complex.I * z)).re • tnbU z‖ ≤ M * ε := by
        rw [norm_smul, hu, mul_one]; exact h4
      have h9 := norm_sub_le (Complex.I * (tnbU z - z) - (tnbP Θ ε z).re • (Complex.I * tnbU z))
        ((fderiv ℝ (tnbP Θ ε) z (Complex.I * z)).re • tnbU z)
      have h10 := norm_sub_le (Complex.I * (tnbU z - z)) ((tnbP Θ ε z).re • (Complex.I * tnbU z))
      have h11 : 2 * ε + M * ε ≤ (2 * N + M * (L + N) + M + 3) * ε := by
        nlinarith [mul_nonneg hN0 hε.le, mul_nonneg (mul_nonneg hM0 (add_nonneg hL0 hN0)) hε.le]
      exact max_le (by simp only; linarith) (by simp only [Real.norm_eq_abs]; linarith)
  · intro u hu q hq
    have hq' := abs_le.1 hq
    have hr : 0 < 1 - q := by linarith
    have h1 : ‖(1 - q) • u‖ = 1 - q := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
    have h2 : tnbU ((1 - q) • u) = u := tnbU_of_smul hr hu
    have h3 : tnbX ((ε⁻¹ * (1 - (1 - q))) ^ 2) = 1 := by
      refine tnbX_one ?_
      have : |ε⁻¹ * (1 - (1 - q))| ≤ 1 / 2 := by
        rw [sub_sub_cancel, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div, div_le_iff₀ hε]
        linarith
      rw [← sq_abs]
      nlinarith [abs_nonneg (ε⁻¹ * (1 - (1 - q)))]
    have h4 : tnbP Θ ε ((1 - q) • u) = (q : ℂ) * Complex.exp ((Θ u : ℂ) * Complex.I) := by
      rw [tnbP_eq Θ hε, h1, h2, h3, one_mul, sub_sub_cancel]
    rw [tnbK, h4, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]


end TNBC2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 → ∃ κ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧
      (∀ z, Function.Injective (fderiv ℝ κ z)) ∧ (∀ z, ‖z‖ ≤ 1 - ε → κ z = (z, 0)) ∧
      (∀ z, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖κ z - (z, 0)‖ ≤ C * ε ∧ ‖fderiv ℝ κ z‖ ≤ C ∧
        ‖fderiv ℝ κ z (Complex.I * z) - (Complex.I * z, 0)‖ ≤ C * ε) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, |q| ≤ ε / 2 →
        κ ((1 - q) • u) = ((1 - q * Real.cos (Θ u)) • u, q * Real.sin (Θ u)) :=
  tnbc_main Θ hΘ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rotation of a collar of the unit circle in `ℂ × ℝ` by the angle `Θ(u)`, equal to the inclusion of `ℂ`
inside the disk of radius `1 - ε`, with bounds that do not depend on `ε`. -/
theorem exists_collar_twist (Θ : ℂ → ℝ) (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 / 4 → ∃ κ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ κ ∧ Function.Injective κ ∧
      (∀ z, Function.Injective (fderiv ℝ κ z)) ∧ (∀ z, ‖z‖ ≤ 1 - ε → κ z = (z, 0)) ∧
      (∀ z, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → ‖κ z - (z, 0)‖ ≤ C * ε ∧ ‖fderiv ℝ κ z‖ ≤ C ∧
        ‖fderiv ℝ κ z (Complex.I * z) - (Complex.I * z, 0)‖ ≤ C * ε) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ q : ℝ, |q| ≤ ε / 2 →
        κ ((1 - q) • u) = ((1 - q * Real.cos (Θ u)) • u, q * Real.sin (Θ u)) := by
  first
  | exact _root_.solution Θ hΘ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
