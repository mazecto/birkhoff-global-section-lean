import Definitions.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_zero_of_forall_ne_ray
import Theorems.Thm_FiniteEnergyPlane_injOn_ball_of_hasStrictFDerivAt

section




/-! Winding numbers of a simple regular loop are `0` or `1`. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology

/-- Winding is constant along a path off the loop. -/
private theorem hea_path {c : ℝ → ℂ} (hc : Continuous c) (hper : Function.Periodic c 1) (γ : ℝ → ℂ)
    (hγ : ContinuousOn γ (Icc 0 1)) (hoff : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, c t ≠ γ l) {k : ℤ}
    (hk : HasLoopWind (fun t => c t - γ 0) k) : HasLoopWind (fun t => c t - γ 1) k := by
  refine hasLoopWind_of_continuousOn_family (a := 0) (b := 1) (fun l t => c t - γ l) ?_ ?_ ?_ hk 1
    (by simp)
  · exact (hc.comp continuous_snd).continuousOn.sub
      (hγ.comp continuous_fst.continuousOn fun p hp => hp.1)
  · intro l _ t
    simp only [hper t]
  · exact fun l hl t => sub_ne_zero.2 (hoff l hl t)

/-- The normal collar of the loop. -/
private noncomputable def heaPsi (c : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := c p.1 + (p.2 : ℂ) * (Complex.I * deriv c p.1)

private theorem heaPsi_contDiff {c : ℝ → ℂ} (hc : ContDiff ℝ 2 c) : ContDiff ℝ 1 (heaPsi c) := by
  have hd : ContDiff ℝ 1 (deriv c) := by
    have : ContDiff ℝ (1 + 1) c := by simpa [one_add_one_eq_two] using hc
    exact (contDiff_succ_iff_deriv.1 this).2.2
  unfold heaPsi
  exact ((hc.of_le (by norm_num)).comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (contDiff_const.mul (hd.comp contDiff_fst)))

private theorem heaPsi_injOn {c : ℝ → ℂ} (hc : ContDiff ℝ 2 c) {t₀ : ℝ} (h0 : deriv c t₀ ≠ 0) :
    ∃ δ > 0, InjOn (heaPsi c) (ball ((t₀, 0) : ℝ × ℝ) δ) := by
  have hP := heaPsi_contDiff hc
  have hs := hP.contDiffAt.hasStrictFDerivAt (x := ((t₀, 0) : ℝ × ℝ)) one_ne_zero
  refine injOn_ball_of_hasStrictFDerivAt hs ?_
  have hdiff := hs.hasFDerivAt
  have e1 : fderiv ℝ (heaPsi c) (t₀, 0) (1, 0) = deriv c t₀ := by
    have h1 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ 0)
    have h2 := hdiff.comp_hasDerivAt t₀ h1
    have h3 : (heaPsi c ∘ fun s : ℝ => (s, (0 : ℝ))) = c := by
      funext s; simp [heaPsi]
    rw [h3] at h2
    exact h2.deriv.symm
  have e2 : fderiv ℝ (heaPsi c) (t₀, 0) (0, 1) = Complex.I * deriv c t₀ := by
    have h1 : HasDerivAt (fun x : ℝ => (t₀, x)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t₀).prodMk (hasDerivAt_id 0)
    have h2 := hdiff.comp_hasDerivAt (0 : ℝ) h1
    have h4 : HasDerivAt (heaPsi c ∘ fun x : ℝ => (t₀, x)) (Complex.I * deriv c t₀) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (Complex.I * deriv c t₀)).const_add (c t₀)
      simpa [heaPsi, Function.comp_def] using this
    exact h2.unique h4
  have key : ∀ p : ℝ × ℝ, fderiv ℝ (heaPsi c) (t₀, 0) p =
      ((p.1 : ℂ) + p.2 * Complex.I) * deriv c t₀ := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul, e1, e2]
    simp only [Complex.real_smul]; ring
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [key] at hp
  have := (mul_eq_zero.1 hp).resolve_right h0
  have hr := congrArg Complex.re this
  have hi := congrArg Complex.im this
  simp at hr hi
  exact Prod.ext hr hi

/-- A thin collar avoids the loop. -/
private theorem heaPsi_off {c : ℝ → ℂ} (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hinj : InjOn c (Ico 0 1)) {t₀ : ℝ} (h0 : deriv c t₀ ≠ 0) :
    ∃ δ > 0, ∀ s x : ℝ, |s - t₀| < δ → |x| < δ → x ≠ 0 → ∀ u, c u ≠ heaPsi c (s, x) := by
  obtain ⟨δ₁, hδ₁, hI⟩ := heaPsi_injOn hc h0
  -- the far part of the loop
  set K : Set ℝ := {u | |u - t₀| ≤ 1 / 2 ∧ δ₁ ≤ |u - t₀|} with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc (a := t₀ - 1 / 2) (b := t₀ + 1 / 2)).of_isClosed_subset ?_ ?_
    · have hab : Continuous fun u : ℝ => |u - t₀| := (continuous_id.sub continuous_const).abs
      exact (isClosed_le hab continuous_const).inter (isClosed_le continuous_const hab)
    · intro u hu
      have := abs_le.1 hu.1
      constructor <;> linarith [this.1, this.2]
  have hfar : c t₀ ∉ c '' K := by
    rintro ⟨u, hu, hcu⟩
    have hfr : ∀ v, c (Int.fract v) = c v := by
      intro v
      have := hper.sub_int_mul_eq (x := v) ⌊v⌋
      rw [mul_one] at this
      exact this
    have h1 : Int.fract u = Int.fract t₀ :=
      hinj ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        (by rw [hfr, hfr, hcu])
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h1
    have h2 := hu.1
    have h3 := hu.2
    rw [hz] at h2 h3
    have hz0 : z = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hz0] at h3; simp at h3; linarith
  have hopen : (c '' K)ᶜ ∈ 𝓝 (heaPsi c (t₀, 0)) := by
    have : heaPsi c (t₀, 0) = c t₀ := by simp [heaPsi]
    rw [this]
    exact (hKc.image hc.continuous).isClosed.isOpen_compl.mem_nhds hfar
  have hnh := (heaPsi_contDiff hc).continuous.continuousAt hopen
  obtain ⟨δ₂, hδ₂, hB⟩ := Metric.mem_nhds_iff.1 hnh
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s x hs hx hx0 u hu => ?_⟩
  have hmem : ∀ δ, |s - t₀| < δ → |x| < δ → ((s, x) : ℝ × ℝ) ∈ ball ((t₀, 0) : ℝ × ℝ) δ := by
    intro δ h1 h2
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using h1) (by simpa [Real.dist_eq] using h2)
  -- move `u` into the window around `t₀`
  set v : ℝ := u - round (u - t₀) with hv
  have hcv : c v = heaPsi c (s, x) := by
    rw [← hu, hv]
    have := hper.sub_int_mul_eq (x := u) (round (u - t₀))
    simpa using this
  have hv1 : |v - t₀| ≤ 1 / 2 := by
    have := abs_sub_round (u - t₀)
    rwa [show v - t₀ = u - t₀ - round (u - t₀) by rw [hv]; ring]
  have hv2 : |v - t₀| < δ₁ := by
    by_contra hge
    have h1 := hB (hmem δ₂ (hs.trans_le (min_le_right _ _)) (hx.trans_le (min_le_right _ _)))
    exact h1 ⟨v, ⟨hv1, not_lt.1 hge⟩, hcv⟩
  have hvm : ((v, 0) : ℝ × ℝ) ∈ ball ((t₀, 0) : ℝ × ℝ) δ₁ := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hv2) (by simpa using hδ₁)
  have := hI hvm (hmem δ₁ (hs.trans_le (min_le_left _ _)) (hx.trans_le (min_le_left _ _)))
    (by simpa [heaPsi] using hcv)
  exact hx0 (congrArg Prod.snd this).symm

/-- One value of the winding number on each side. -/
private theorem hea_side {c : ℝ → ℂ} (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hinj : InjOn c (Ico 0 1)) (h0 : ∀ t, deriv c t ≠ 0) (σ : ℝ) (hσ : |σ| = 1) :
    ∃ k : ℤ, ∀ s, ∃ ε > 0, ∀ x ∈ Ioo 0 ε, HasLoopWind (fun t => c t - heaPsi c (s, σ * x)) k := by
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hPc := (heaPsi_contDiff hc).continuous
  have hloc : ∀ t₀, ∃ δ > 0, ∃ k : ℤ, ∀ s, |s - t₀| < δ → ∀ x ∈ Ioo 0 δ,
      HasLoopWind (fun t => c t - heaPsi c (s, σ * x)) k := by
    intro t₀
    obtain ⟨δ, hδ, hoff⟩ := heaPsi_off hc hper hinj (h0 t₀)
    have hoff' : ∀ s x : ℝ, |s - t₀| < δ → x ∈ Ioo 0 δ → ∀ u, c u ≠ heaPsi c (s, σ * x) := by
      intro s x hs hx
      refine hoff s (σ * x) hs ?_ (mul_ne_zero hσ0 hx.1.ne')
      rw [abs_mul, hσ, one_mul, abs_of_pos hx.1]; exact hx.2
    have hb : δ / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
    obtain ⟨k, hk⟩ := exists_hasLoopWind (fun t => c t - heaPsi c (t₀, σ * (δ / 2)))
      (hc.continuous.sub continuous_const) (fun t => by simp only [hper t])
      (fun t => sub_ne_zero.2 (hoff' t₀ _ (by simpa using hδ) hb t))
    refine ⟨δ, hδ, k, fun s hs x hx => ?_⟩
    have hγc : Continuous fun l : ℝ =>
        heaPsi c (t₀ + l * (s - t₀), σ * (δ / 2 + l * (x - δ / 2))) := by
      refine hPc.comp (Continuous.prodMk ?_ ?_) <;> fun_prop
    have := hea_path hc.continuous hper
      (fun l => heaPsi c (t₀ + l * (s - t₀), σ * (δ / 2 + l * (x - δ / 2)))) hγc.continuousOn ?_
      (k := k) (by simpa using hk)
    · simpa using this
    · intro l hl
      refine hoff' _ _ ?_ ⟨?_, ?_⟩
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hl.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans_lt hs
      · nlinarith [hl.1, hl.2, hx.1, hx.2, mul_nonneg hl.1 hx.1.le]
      · nlinarith [hl.1, hl.2, hx.1, hx.2, mul_nonneg hl.1 (sub_nonneg.2 hx.2.le)]
  choose δ hδ k hk using hloc
  have hconst : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq k).2 fun t₀ => ?_
    filter_upwards [ball_mem_nhds t₀ (hδ t₀)] with s hs
    have hx : min (δ s) (δ t₀) / 2 ∈ Ioo 0 (δ s) := by
      have := lt_min (hδ s) (hδ t₀)
      exact ⟨by linarith, by linarith [min_le_left (δ s) (δ t₀)]⟩
    have hx' : min (δ s) (δ t₀) / 2 ∈ Ioo 0 (δ t₀) := by
      have := lt_min (hδ s) (hδ t₀)
      exact ⟨by linarith, by linarith [min_le_right (δ s) (δ t₀)]⟩
    exact hasLoopWind_unique (hk s s (by simpa using hδ s) _ hx)
      (hk t₀ s (by simpa [Real.dist_eq] using hs) _ hx')
  refine ⟨k 0, fun s => ⟨δ s, hδ s, fun x hx => ?_⟩⟩
  rw [hconst.apply_eq_of_preconnectedSpace 0 s]
  exact hk s s (by simpa using hδ s) x hx

/-- Off the loop, the winding number is one of the two side values. -/
private theorem hea_two {c : ℝ → ℂ} (hc : ContDiff ℝ 2 c) (hper : Function.Periodic c 1)
    (hinj : InjOn c (Ico 0 1)) (h0 : ∀ t, deriv c t ≠ 0) :
    ∃ k₁ k₂ : ℤ, ∀ y : ℂ, (∀ t, c t ≠ y) →
      HasLoopWind (fun t => c t - y) k₁ ∨ HasLoopWind (fun t => c t - y) k₂ := by
  obtain ⟨k₁, h₁⟩ := hea_side hc hper hinj h0 1 (by simp)
  obtain ⟨k₂, h₂⟩ := hea_side hc hper hinj h0 (-1) (by simp)
  refine ⟨k₁, k₂, fun y hy => ?_⟩
  -- the nearest point of the loop
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, ∀ t, dist y (c t₀) ≤ dist y (c t) := by
    obtain ⟨t₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, by simp⟩ (continuous_const.dist hc.continuous : Continuous fun t => dist y (c t)).continuousOn
    refine ⟨t₀, fun t => ?_⟩
    have hf : c (Int.fract t) = c t := by
      have := hper.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      exact this
    rw [← hf]
    exact hmin ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  set d : ℂ := y - c t₀ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 (hy t₀).symm
  have hcd : HasDerivAt c (deriv c t₀) t₀ := (hc.differentiable (by norm_num) t₀).hasDerivAt
  -- it is normal to the loop
  have horth : d.re * (deriv c t₀).re + d.im * (deriv c t₀).im = 0 := by
    have hre : HasDerivAt (fun t => (y - c t).re) (-(deriv c t₀).re) t₀ := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hcd.const_sub y)
      simpa [Function.comp_def] using this
    have him : HasDerivAt (fun t => (y - c t).im) (-(deriv c t₀).im) t₀ := by
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hcd.const_sub y)
      simpa [Function.comp_def] using this
    have hsum := (hre.mul hre).add (him.mul him)
    have hmin : IsLocalMin (fun t => (y - c t).re * (y - c t).re + (y - c t).im * (y - c t).im) t₀ := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h1 := ht₀ t
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
      exact h2
    have := hmin.hasDerivAt_eq_zero hsum
    simp only [← hd] at this
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, d = (x : ℂ) * (Complex.I * deriv c t₀) := by
    have hw := h0 t₀
    set w := deriv c t₀
    have hn : 0 < w.re * w.re + w.im * w.im := by
      have := Complex.normSq_pos.2 hw
      rwa [Complex.normSq_apply] at this
    refine ⟨(d.im * w.re - d.re * w.im) * (w.re * w.re + w.im * w.im)⁻¹, ?_⟩
    have hNi := mul_inv_cancel₀ hn.ne'
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      linear_combination w.re * (w.re * w.re + w.im * w.im)⁻¹ * horth - d.re * hNi
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      linear_combination w.im * (w.re * w.re + w.im * w.im)⁻¹ * horth - d.im * hNi
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact hd0 hx
  have hseg : ∀ l ∈ Ioc (0 : ℝ) 1, ∀ t, c t ≠ c t₀ + (l : ℂ) * d := by
    intro l hl t ht
    have h1 := ht₀ t
    have h2 : y - c t = ((1 - l : ℝ) : ℂ) * d := by rw [ht, hd]; push_cast; ring
    rw [dist_eq_norm, dist_eq_norm, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hl.2])] at h1
    have : 0 < ‖d‖ := norm_pos_iff.2 hd0
    nlinarith [hl.1]
  have main : ∀ (σ : ℝ) (k : ℤ), |σ| = 1 → 0 < σ * x →
      (∀ s, ∃ ε > 0, ∀ x ∈ Ioo 0 ε, HasLoopWind (fun t => c t - heaPsi c (s, σ * x)) k) →
      HasLoopWind (fun t => c t - y) k := by
    intro σ k hσ hσx hk
    obtain ⟨ε, hε, hk⟩ := hk t₀
    set l₀ : ℝ := min 1 (ε / (2 * (σ * x))) with hl₀
    have hl₀p : 0 < l₀ := lt_min one_pos (by positivity)
    have hl₀1 : l₀ ≤ 1 := min_le_left _ _
    have hle : l₀ * (σ * x) < ε := by
      have : l₀ * (σ * x) ≤ ε / (2 * (σ * x)) * (σ * x) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hσx.le
      have h3 : ∀ q : ℝ, q ≠ 0 → ε / (2 * q) * q = ε / 2 := fun q hq => by field_simp
      have h2 := h3 (σ * x) hσx.ne'
      linarith
    have hσ2 : σ * σ = 1 := by
      have := congrArg (· ^ 2) hσ; simp only [sq_abs] at this; nlinarith
    have hstart := hk (l₀ * (σ * x)) ⟨by positivity, hle⟩
    have heq : heaPsi c (t₀, σ * (l₀ * (σ * x))) = c t₀ + (l₀ : ℂ) * d := by
      have : σ * (l₀ * (σ * x)) = l₀ * x := by linear_combination l₀ * x * hσ2
      rw [this, hx]; simp only [heaPsi]; push_cast; ring
    rw [heq] at hstart
    have := hea_path hc.continuous hper (fun l => c t₀ + ((l₀ + l * (1 - l₀) : ℝ) : ℂ) * d)
      (by fun_prop) (fun l hl => hseg _ ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩)
      (k := k) (by simpa using hstart)
    simpa [hd] using this
  rcases lt_or_gt_of_ne hx0 with h | h
  · exact Or.inr (main (-1) k₂ (by simp) (by linarith) h₂)
  · exact Or.inl (main 1 k₁ (by simp) (by linarith) h₁)

/-- Far from the loop the winding number vanishes. -/
private theorem hea_outside {c : ℝ → ℂ} (hc : Continuous c) (hper : Function.Periodic c 1) {R : ℝ}
    (hR : ∀ t, c t ∈ closedBall (0 : ℂ) R) {y : ℂ} (hy : y ∉ closedBall (0 : ℂ) R) :
    HasLoopWind (fun t => c t - y) 0 := by
  have hy' : R < ‖y‖ := by simpa using hy
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (by simpa using hR 0)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hR0.trans_lt hy')
  refine hasLoopWind_zero_of_forall_ne_ray _ (hc.sub continuous_const)
    (fun t => by simp only [hper t]) y hy0 fun t s hs h => ?_
  have h1 : c t = ((1 + s : ℝ) : ℂ) * y := by push_cast; linear_combination h
  have h2 : ‖c t‖ ≤ R := by simpa using hR t
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h2
  nlinarith [norm_nonneg y]

private theorem hasLoopWind_sub_zero_or_one_of_injOn_aux (c : ℝ → ℂ) (hc : ContDiff ℝ 2 c)
    (hper : Function.Periodic c 1) (hinj : Set.InjOn c (Set.Ico 0 1)) (h0 : ∀ t, deriv c t ≠ 0)
    (z₀ : ℂ) (hz₀ : HasLoopWind (fun t => c t - z₀) 1) (y : ℂ) (hy : ∀ t, c t ≠ y) :
    HasLoopWind (fun t => c t - y) 0 ∨ HasLoopWind (fun t => c t - y) 1 := by
  obtain ⟨k₁, k₂, hk⟩ := hea_two hc hper hinj h0
  obtain ⟨R, hR⟩ : ∃ R, ∀ t, c t ∈ closedBall (0 : ℂ) R := by
    obtain ⟨R, hR⟩ := (hper.isBounded_of_continuous one_ne_zero hc.continuous).subset_closedBall 0
    exact ⟨R, fun t => hR ⟨t, rfl⟩⟩
  have hfar : ((|R| + 1 : ℝ) : ℂ) ∉ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, not_le]
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self R]
  have hz := hea_outside hc.continuous hper hR hfar
  have a0 := hk _ fun t h => hz.2.2.1 t (sub_eq_zero.2 h)
  have a1 := hk _ fun t h => hz₀.2.2.1 t (sub_eq_zero.2 h)
  have b0 : k₁ = 0 ∨ k₂ = 0 := a0.imp (hasLoopWind_unique · hz) (hasLoopWind_unique · hz)
  have b1 : k₁ = 1 ∨ k₂ = 1 := a1.imp (hasLoopWind_unique · hz₀) (hasLoopWind_unique · hz₀)
  have := hk y hy
  rcases b0 with rfl | rfl <;> rcases b1 with h | h <;> first | omega | (subst h; tauto)

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution (c : ℝ → ℂ) (hc : ContDiff ℝ 2 c)
    (hper : Function.Periodic c 1) (hinj : Set.InjOn c (Set.Ico 0 1)) (h0 : ∀ t, deriv c t ≠ 0)
    (z₀ : ℂ) (hz₀ : HasLoopWind (fun t => c t - z₀) 1) (y : ℂ) (hy : ∀ t, c t ≠ y) :
    HasLoopWind (fun t => c t - y) 0 ∨ HasLoopWind (fun t => c t - y) 1 :=
  hasLoopWind_sub_zero_or_one_of_injOn_aux c hc hper hinj h0 z₀ hz₀ y hy

end

namespace FiniteEnergyPlane

/-- Winding numbers of a simple regular loop. Let `c : ℝ → ℂ` be a `1`-periodic loop of class `C²`
that is injective on `[0, 1)` and has nowhere vanishing derivative. If `c` winds once around some
point `z₀`, then its winding number around every point off the loop is `0` or `1`. -/
theorem hasLoopWind_sub_zero_or_one_of_injOn (c : ℝ → ℂ) (hc : ContDiff ℝ 2 c)
    (hper : Function.Periodic c 1) (hinj : Set.InjOn c (Set.Ico 0 1)) (h0 : ∀ t, deriv c t ≠ 0)
    (z₀ : ℂ) (hz₀ : HasLoopWind (fun t => c t - z₀) 1) (y : ℂ) (hy : ∀ t, c t ≠ y) :
    HasLoopWind (fun t => c t - y) 0 ∨ HasLoopWind (fun t => c t - y) 1 := by
  first
  | exact _root_.solution c hc hper hinj h0 z₀ hz₀ y hy
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
