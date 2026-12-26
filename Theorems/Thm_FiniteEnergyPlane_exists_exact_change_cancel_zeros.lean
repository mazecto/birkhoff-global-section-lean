import Definitions.Def_FiniteEnergyPlane_Setting
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_one_graph
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_FiniteEnergyPlane_exists_add_fderiv_ne_zero_of_isCompact

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The area form `ω(a, b) = a₁ b₂ - a₂ b₁` on `ℂ`. -/
private def elmW (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- `X(p)` is a nonpositive multiple of the Hamiltonian vector of `F` at `p`. -/
private def ElmBad (X : ℂ → ℂ) (F : ℂ → ℝ) (p : ℂ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ w : ℂ, elmW (X p) w = -(c * fderiv ℝ F p w)

/-- `F` and its derivative along `X` have the same strict sign at `p`. -/
private def ElmStrong (X : ℂ → ℂ) (F : ℂ → ℝ) (p : ℂ) : Prop :=
  (0 < F p ∧ 0 < fderiv ℝ F p (X p)) ∨ (F p < 0 ∧ fderiv ℝ F p (X p) < 0)

set_option maxHeartbeats 1600000 in
/-- Local defining function of a leaf ending at `0` along the positive real axis. -/
private theorem elm_end_normal (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hX0 : X 0 = 0) (ν : ℝ) (hν : ν ≠ 0)
    (hA1 : fderiv ℝ X 0 1 = (ν : ℂ)) (hl : 0 < (fderiv ℝ X 0 Complex.I).im) (a : ℝ) (ha : a * ν < 0)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ ((a : ℂ) * X (σ t)) t) (hσ0 : Tendsto σ atTop (𝓝 0))
    (hne : ∀ t, σ t ≠ 0) (hdir : ∀ δ > 0, ∀ᶠ t in atTop, |(σ t).im| ≤ δ * (σ t).re) :
    ∃ F : ℂ → ℝ, ContDiff ℝ 1 F ∧ F 0 = 0 ∧ ν * fderiv ℝ F 0 Complex.I < 0 ∧
      (∀ᶠ t in atTop, F (σ t) = 0 ∧ fderiv ℝ F (σ t) (Complex.I * X (σ t)) < 0) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ), p = 0 ∨ (∃ t, p = σ t) ∨ (0 < p.re ∧ ElmStrong X F p) ∨
        (p.re ≤ 0 ∧ ¬ ElmBad X F p) := by
  set A := fderiv ℝ X 0 with hA
  set l := (A Complex.I).im with hl'
  set κ := (A Complex.I).re with hκ
  have hAw : ∀ w : ℂ, (A w).re = ν * w.re + κ * w.im ∧ (A w).im = l * w.im := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have : A w = w.re • (ν : ℂ) + w.im • A Complex.I := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, hA1]
    rw [this]
    constructor
    · simp [hκ]; ring
    · simp [hl']; ring
  have hν' : 0 < |ν| := abs_pos.2 hν
  -- constants
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ l / 8 ∧ ε ≤ |ν| / 8 ∧ |κ| * (2 * ε / l) ≤ |ν| / 8 := by
    refine ⟨min (l / 8) (min (|ν| / 8) (|ν| * l / (16 * (|κ| + 1)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    set ε := min (l / 8) (min (|ν| / 8) (|ν| * l / (16 * (|κ| + 1))))
    have h1 : ε ≤ |ν| * l / (16 * (|κ| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h0 : 0 < ε := by positivity
    rw [mul_div_assoc', div_le_iff₀ hl]
    nlinarith [abs_nonneg κ]
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ 1 ∧ |κ| * δ ≤ |ν| / 8 ∧ |κ| * δ ≤ l / 8 := by
    refine ⟨min 1 (min (|ν| / (8 * (|κ| + 1))) (l / (8 * (|κ| + 1)))), by positivity, min_le_left _ _, ?_, ?_⟩
    all_goals
      set δ := min 1 (min (|ν| / (8 * (|κ| + 1))) (l / (8 * (|κ| + 1))))
      have h1 : δ ≤ |ν| / (8 * (|κ| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ ≤ l / (8 * (|κ| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h0 : 0 < δ := by positivity
      rw [le_div_iff₀ (by positivity)] at h1 h2
      nlinarith [abs_nonneg κ]
  have hst : ∀ ε' > 0, ∃ r > 0, ∀ p ∈ ball (0 : ℂ) r, ∀ q ∈ ball (0 : ℂ) r,
      ‖X p - X q - A (p - q)‖ ≤ ε' * ‖p - q‖ := by
    intro ε' hε'
    have h := (hX.contDiffAt (x := (0 : ℂ))).hasStrictFDerivAt one_ne_zero
    have h2 := (hasStrictFDerivAt_iff_isLittleO.1 h).def hε'
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨r, hr, fun p hp q hq => h3 (p, q) ?_⟩
    rw [mem_ball, Prod.dist_eq]; exact max_lt hp hq
  obtain ⟨r, hr, hXr⟩ := hst ε hε
  have hX1 : ∀ p ∈ ball (0 : ℂ) r, |(X p).re - (ν * p.re + κ * p.im)| ≤ ε * (|p.re| + |p.im|) ∧
      |(X p).im - l * p.im| ≤ ε * (|p.re| + |p.im|) := by
    intro p hp
    have h := hXr p hp 0 (mem_ball_self hr)
    rw [hX0, sub_zero, sub_zero] at h
    have h2 : ε * ‖p‖ ≤ ε * (|p.re| + |p.im|) :=
      mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im p) hε.le
    have h3 := (Complex.abs_re_le_norm _).trans (h.trans h2)
    have h4 := (Complex.abs_im_le_norm _).trans (h.trans h2)
    rw [Complex.sub_re, (hAw p).1] at h3
    rw [Complex.sub_im, (hAw p).2] at h4
    exact ⟨h3, h4⟩
  -- the curve near its end
  have hball : ∀ r' > 0, ∀ᶠ t in atTop, σ t ∈ ball (0 : ℂ) r' := fun r' hr' =>
    hσ0.eventually (ball_mem_nhds _ hr')
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hball r hr).and (hdir δ hδ))
  have hypos : ∀ t ≥ T, 0 < (σ t).re := by
    intro t ht
    have h1 := (hT t ht).2
    have h2 : 0 ≤ (σ t).re := by
      by_contra hcon
      have := abs_nonneg (σ t).im
      nlinarith [not_le.1 hcon]
    refine lt_of_le_of_ne h2 fun h3 => hne t ?_
    rw [← h3, mul_zero] at h1
    exact Complex.ext h3.symm (abs_nonpos_iff.1 h1)
  have haν : 0 < |a| := abs_pos.2 fun h => by simp [h] at ha
  -- sign of the real part of `X`
  have hXre : ∀ p ∈ ball (0 : ℂ) r, 0 < p.re → |p.im| ≤ δ * p.re →
      |(X p).re - ν * p.re| ≤ |ν| / 2 * p.re := by
    intro p hp h0 him
    have h1 := (hX1 p hp).1
    rw [abs_of_pos h0] at h1
    have h2 : |κ * p.im| ≤ |ν| / 8 * p.re := by
      rw [abs_mul]
      calc |κ| * |p.im| ≤ |κ| * (δ * p.re) := mul_le_mul_of_nonneg_left him (abs_nonneg _)
        _ = |κ| * δ * p.re := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hδ2 h0.le
    have h3 : ε * (p.re + |p.im|) ≤ |ν| / 8 * (2 * p.re) :=
      mul_le_mul hε2 (by nlinarith) (by positivity) (by positivity)
    have h4 : (X p).re - ν * p.re = ((X p).re - (ν * p.re + κ * p.im)) + κ * p.im := by ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have hsgn : ∀ p ∈ ball (0 : ℂ) r, 0 < p.re → |p.im| ≤ δ * p.re →
      0 < ν * (X p).re ∧ |ν| / 2 * p.re ≤ |(X p).re| := by
    intro p hp h0 him
    have h1 := abs_le.1 (hXre p hp h0 him)
    rcases lt_or_gt_of_ne hν with h | h
    · rw [abs_of_neg h] at h1 ⊢
      have : (X p).re ≤ ν / 2 * p.re := by linarith [h1.2]
      have h2 : ν / 2 * p.re < 0 := mul_neg_of_neg_of_pos (by linarith) h0
      refine ⟨mul_pos_of_neg_of_neg h (by linarith), ?_⟩
      rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos h] at h1 ⊢
      have : ν / 2 * p.re ≤ (X p).re := by linarith [h1.1]
      have h2 : 0 < ν / 2 * p.re := by positivity
      refine ⟨mul_pos h (by linarith), ?_⟩
      rw [abs_of_pos (by linarith)]; linarith
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  have hdre : ∀ t, HasDerivAt (fun t => (σ t).re) (a * (X (σ t)).re) t := fun t => by
    have h := (Complex.reCLM.hasFDerivAt (x := σ t)).comp_hasDerivAt t (hσ t)
    have h' : Complex.reCLM ((a : ℂ) * X (σ t)) = a * (X (σ t)).re := by simp
    rw [h'] at h
    exact h
  have hdim : ∀ t, HasDerivAt (fun t => (σ t).im) (a * (X (σ t)).im) t := fun t => by
    have h := (Complex.imCLM.hasFDerivAt (x := σ t)).comp_hasDerivAt t (hσ t)
    have h' : Complex.imCLM ((a : ℂ) * X (σ t)) = a * (X (σ t)).im := by simp
    rw [h'] at h
    exact h
  have hXσ : Continuous fun t => X (σ t) := hX.continuous.comp hσc
  have ha0 : a ≠ 0 := abs_pos.1 haν
  obtain ⟨S, b, hb, hS1, hSneg, hSsurj, hSσ⟩ := exists_contDiff_one_graph
    (fun t => (σ t).im) (fun t => (σ t).re) (fun t => a * (X (σ t)).im) (fun t => a * (X (σ t)).re) T
    hdre hdim (continuous_const.mul (Complex.continuous_re.comp hXσ))
    (continuous_const.mul (Complex.continuous_im.comp hXσ))
    (fun t ht => by
      have h1 := (hsgn _ (hT t ht).1 (hypos t ht) (hT t ht).2).1
      have h2 : 0 < ν ^ 2 := by positivity
      have h3 : (a * ν) * (ν * (X (σ t)).re) < 0 := mul_neg_of_neg_of_pos ha h1
      by_contra hcon
      have h4 : 0 ≤ a * (X (σ t)).re := not_lt.1 hcon
      nlinarith)
    hypos ((Complex.continuous_re.tendsto 0).comp hσ0) hdir
    (fun ε₀ hε₀ => by
      -- `X.im / X.re → 0` along the curve
      set ε₁ := ε₀ * |ν| / (4 * (l + 2)) with hε₁
      have hε₁0 : 0 < ε₁ := by positivity
      obtain ⟨r₁, hr₁, hXr₁⟩ := hst ε₁ hε₁0
      filter_upwards [hball r₁ hr₁, hdir ε₁ hε₁0, eventually_ge_atTop T, hdir 1 one_pos] with t h1 h2 h3 h5
      have h0 := hypos t h3
      have h4 := (hsgn _ (hT t h3).1 h0 (hT t h3).2).2
      rw [mul_div_mul_left _ _ ha0, abs_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) h4)]
      have h6 := hXr₁ _ h1 0 (mem_ball_self hr₁)
      rw [hX0, sub_zero, sub_zero] at h6
      have h7 := (Complex.abs_im_le_norm _).trans h6
      rw [Complex.sub_im, (hAw _).2] at h7
      have h8 := Complex.norm_le_abs_re_add_abs_im (σ t)
      rw [abs_of_pos h0] at h8
      have h9 : |(X (σ t)).im| ≤ |(X (σ t)).im - l * (σ t).im| + l * |(σ t).im| := by
        have := abs_add_le ((X (σ t)).im - l * (σ t).im) (l * (σ t).im)
        rwa [sub_add_cancel, abs_mul l, abs_of_pos hl] at this
      have h10 : ε₁ * ‖σ t‖ ≤ ε₁ * (2 * (σ t).re) := mul_le_mul_of_nonneg_left (by linarith) hε₁0.le
      have h11 : l * |(σ t).im| ≤ l * (ε₁ * (σ t).re) := mul_le_mul_of_nonneg_left h2 hl.le
      have h12 : ε₁ * (l + 2) = ε₀ * |ν| / 4 := by rw [hε₁]; field_simp
      have h13 : ε₀ * (|ν| / 2 * (σ t).re) ≤ ε₀ * |(X (σ t)).re| := mul_le_mul_of_nonneg_left h4 hε₀.le
      have h14 : |(X (σ t)).im| ≤ ε₁ * (l + 2) * (σ t).re := by nlinarith
      rw [h12] at h14
      have h15 : 0 < ε₀ * |ν| * (σ t).re := by positivity
      nlinarith)
  have hSd : ∀ y, HasDerivAt S (deriv S y) y := fun y => (hS1.differentiable one_ne_zero y).hasDerivAt
  have hSc : Continuous (deriv S) := hS1.continuous_deriv le_rfl
  -- the sign
  obtain ⟨ς, hς2, hςν⟩ : ∃ ς : ℝ, ς * ς = 1 ∧ ς * ν = -|ν| := by
    rcases lt_or_gt_of_ne hν with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_neg h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_pos h]; ring⟩
  set F : ℂ → ℝ := fun p => ς * (p.im - S p.re) with hF
  have hFs : ContDiff ℝ 1 F := contDiff_const.mul (Complex.imCLM.contDiff.sub (hS1.comp Complex.reCLM.contDiff))
  have hFd : ∀ p w, fderiv ℝ F p w = ς * (w.im - deriv S p.re * w.re) := by
    intro p w
    have h1 := (hSd p.re).comp_hasFDerivAt p Complex.reCLM.hasFDerivAt
    have h2 := ((Complex.imCLM.hasFDerivAt (x := p)).sub h1).const_mul ς
    have h3 : fderiv ℝ F p = ς • (Complex.imCLM - deriv S p.re • Complex.reCLM) := h2.fderiv
    rw [h3]; simp
  -- a small ball
  obtain ⟨r₁, hr₁, hr₁r, hr₁b, hr₁S⟩ : ∃ r₁ > 0, 3 * r₁ ≤ r ∧ r₁ ≤ b ∧ ∀ y, |y| < r₁ → |deriv S y| < δ := by
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), |deriv S y| < δ := by
      have : ContinuousAt (fun y => |deriv S y|) 0 := hSc.abs.continuousAt
      refine this.eventually (gt_mem_nhds ?_)
      simp only [(hSneg 0 le_rfl).2, abs_zero]; exact hδ
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min r₂ (min b (r / 3)), by positivity, ?_, (min_le_right _ _).trans (min_le_left _ _), fun y hy =>
      h2 (by simpa using hy.trans_le (min_le_left _ _))⟩
    linarith [(min_le_right r₂ (min b (r / 3))).trans (min_le_right _ _)]
  have htan : ∀ t > T, (σ t).re < b → S (σ t).re = (σ t).im ∧
      (X (σ t)).im = deriv S (σ t).re * (X (σ t)).re ∧ (X (σ t)).re ≠ 0 := by
    intro t ht htb
    have h1 := hSσ t ht htb
    have h2 := (hsgn _ (hT t ht.le).1 (hypos t ht.le) (hT t ht.le).2).1
    have h3 : (X (σ t)).re ≠ 0 := fun h => by simp [h] at h2
    refine ⟨h1.1, ?_, h3⟩
    rw [h1.2, mul_div_mul_left _ _ ha0, div_mul_cancel₀ _ h3]
  have hX0re : ∀ p, ς * ν * (ν * p) = -|ν| * (ν * p) := fun p => by rw [hςν]
  refine ⟨F, hFs, ?_, ?_, ?_, ?_⟩
  · simp [hF, (hSneg 0 le_rfl).1]
  · rw [hFd]
    simp only [Complex.I_im, Complex.I_re, mul_zero, sub_zero, mul_one]
    nlinarith
  · filter_upwards [eventually_gt_atTop T, hball b hb] with t ht htb
    have hreb : (σ t).re < b :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt (by simpa using htb)
    obtain ⟨h1, h2, h3⟩ := htan t ht hreb
    refine ⟨by simp [hF, h1], ?_⟩
    rw [hFd]
    have h4 := (hsgn _ (hT t ht.le).1 (hypos t ht.le) (hT t ht.le).2).1
    have h5 : ς * (X (σ t)).re < 0 := by
      have h6 : ς * ν * (ν * (X (σ t)).re) < 0 := by
        rw [hςν]; exact mul_neg_of_neg_of_pos (by linarith) h4
      by_contra hcon
      have h7 : 0 < ν ^ 2 := by positivity
      nlinarith [not_lt.1 hcon]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub]
    rw [h2]
    have h8 : ς * ((X (σ t)).re - deriv S (σ t).re * -(deriv S (σ t).re * (X (σ t)).re)) =
        ς * (X (σ t)).re * (1 + deriv S (σ t).re ^ 2) := by ring
    rw [h8]
    exact mul_neg_of_neg_of_pos h5 (by positivity)
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr₁] with p hp
    have hpn : ‖p‖ < r₁ := by simpa using hp
    have hpre := (Complex.abs_re_le_norm p).trans_lt hpn
    have hpim := (Complex.abs_im_le_norm p).trans_lt hpn
    have hpr : p ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hp
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    refine Or.inr ?_
    by_cases hre : 0 < p.re
    · -- the side of the leaf
      rw [abs_of_pos hre] at hpre
      obtain ⟨t, ht, hte⟩ := hSsurj p.re ⟨hre, hpre.trans_le hr₁b⟩
      obtain ⟨h1, h2, h3⟩ := htan t ht (by rw [hte]; exact hpre.trans_le hr₁b)
      have hσim : |(σ t).im| ≤ p.re := by
        have := (hT t ht.le).2
        rw [hte] at this
        nlinarith
      have hσr : σ t ∈ ball (0 : ℂ) r := (hT t ht.le).1
      by_cases hd : p.im = (σ t).im
      · exact Or.inl ⟨t, Complex.ext hte.symm hd⟩
      refine Or.inr (Or.inl ⟨hre, ?_⟩)
      rw [hte] at h1 h2
      set d := p.im - (σ t).im with hd'
      have hd0 : d ≠ 0 := sub_ne_zero.2 hd
      have hdiff : p - σ t = (d : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hd', hte]
      have h4 := hXr p hpr _ hσr
      rw [hdiff] at h4
      have h5 := (Complex.abs_re_le_norm _).trans h4
      have h6 := (Complex.abs_im_le_norm _).trans h4
      have h7 := hAw ((d : ℂ) * Complex.I)
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, Complex.sub_re, Complex.sub_im] at h5 h6 h7
      rw [h7.1] at h5
      rw [h7.2] at h6
      have hs := hr₁S p.re (by rwa [abs_of_pos hre])
      set s := deriv S p.re with hs'
      -- the derivative of `p.im - S p.re` along `X`
      have h8 : |((X p).im - s * (X p).re) - l * d| ≤ l / 2 * |d| := by
        have e1 : ((X p).im - s * (X p).re) - l * d =
            ((X p).im - (X (σ t)).im - l * d) - s * ((X p).re - (X (σ t)).re - κ * d) - s * (κ * d) := by
          rw [h2]; ring
        have e2 : |s * ((X p).re - (X (σ t)).re - κ * d)| ≤ 1 * (ε * |d|) := by
          rw [abs_mul]
          exact mul_le_mul (hs.le.trans hδ1) h5 (abs_nonneg _) zero_le_one
        have e3 : |s * (κ * d)| ≤ l / 8 * |d| := by
          rw [abs_mul, abs_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := mul_le_mul_of_nonneg_left hs.le (abs_nonneg κ)
          linarith
        rw [e1]
        have habs : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
          simpa only [Real.norm_eq_abs] using norm_sub_le a b
        have e4 := habs (((X p).im - (X (σ t)).im - l * d) - s * ((X p).re - (X (σ t)).re - κ * d)) (s * (κ * d))
        have e5 := habs ((X p).im - (X (σ t)).im - l * d) (s * ((X p).re - (X (σ t)).re - κ * d))
        have e6 : ε * |d| ≤ l / 8 * |d| := mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)
        have e7 : 0 ≤ l * |d| := mul_nonneg hl.le (abs_nonneg _)
        linarith
      have h9 : 0 < d * ((X p).im - s * (X p).re) := by
        have h10 := abs_le.1 h8
        rcases lt_or_gt_of_ne hd0 with h | h
        · rw [abs_of_neg h] at h10
          refine mul_pos_of_neg_of_neg h ?_
          have h11 : l * d < 0 := mul_neg_of_pos_of_neg hl h
          linarith [h10.2]
        · rw [abs_of_pos h] at h10
          refine mul_pos h ?_
          have h11 : 0 < l * d := mul_pos hl h
          linarith [h10.1]
      have hFp : F p = ς * d := by simp only [hF, hd']; rw [h1]
      have hFX : fderiv ℝ F p (X p) = ς * ((X p).im - s * (X p).re) := hFd p _
      have h10 : 0 < F p * fderiv ℝ F p (X p) := by
        rw [hFp, hFX]
        have : ς * d * (ς * ((X p).im - s * (X p).re)) = (ς * ς) * (d * ((X p).im - s * (X p).re)) := by ring
        rw [this, hς2, one_mul]; exact h9
      exact pos_and_pos_or_neg_and_neg_of_mul_pos h10
    · -- beyond the end
      push_neg at hre
      refine Or.inr (Or.inr ⟨hre, ?_⟩)
      rintro ⟨c, hc, hbad⟩
      have b1 := hbad 1
      have b2 := hbad Complex.I
      rw [hFd, (hSneg _ hre).2] at b1 b2
      simp only [elmW, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
        sub_zero, zero_sub, neg_zero, neg_eq_zero] at b1 b2
      have h1 := hX1 p hpr
      rw [b1, zero_sub, abs_neg, abs_mul, abs_of_pos hl] at h1
      have h2 : |p.im| ≤ 2 * ε / l * |p.re| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl]
        nlinarith [h1.2, abs_nonneg p.im]
      have hre0 : p.re ≠ 0 := by
        intro h
        rw [h, abs_zero, mul_zero] at h2
        exact hp0 (Complex.ext h (abs_nonpos_iff.1 h2))
      have hrel : p.re < 0 := lt_of_le_of_ne hre hre0
      rw [abs_of_neg hrel] at h1 h2
      have h3 : 2 * ε / l ≤ 1 := by rw [div_le_one hl]; linarith
      have h4 : |p.im| ≤ -p.re := h2.trans (by nlinarith)
      have h5 : |κ * p.im| ≤ |ν| / 8 * -p.re := by
        rw [abs_mul]
        calc |κ| * |p.im| ≤ |κ| * (2 * ε / l * -p.re) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |κ| * (2 * ε / l) * -p.re := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hε3 (by linarith)
      have h6 : ε * (-p.re + |p.im|) ≤ |ν| / 8 * (2 * -p.re) :=
        mul_le_mul hε2 (by linarith) (by linarith [abs_nonneg p.im]) (by positivity)
      have h7 : |(X p).re - ν * p.re| ≤ |ν| / 2 * -p.re := by
        have : (X p).re - ν * p.re = ((X p).re - (ν * p.re + κ * p.im)) + κ * p.im := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        nlinarith [h1.1]
      -- `ς X.re = -c ≤ 0`, while `ς ν p.re > 0`
      have h8 : ς * (X p).re = -c := by rw [b2]; linear_combination (-c) * hς2
      have h9 : |ς| = 1 := by
        have : |ς| * |ς| = 1 := by rw [← abs_mul, hς2, abs_one]
        nlinarith [abs_nonneg ς]
      have h10 : |ς * (X p).re - ς * ν * p.re| ≤ |ν| / 2 * -p.re := by
        rw [mul_assoc, ← mul_sub, abs_mul, h9, one_mul]; exact h7
      rw [h8, hςν] at h10
      have h11 := (abs_le.1 h10).1
      have h12 : 0 < |ν| * -p.re := mul_pos hν' (by linarith)
      nlinarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff ComplexConjugate

private theorem elm_conj_mul {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num

private theorem elmW_eq (a b : ℂ) : elmW a b = (conj a * b).im := by
  simp [elmW]; ring

private theorem elmW_rot {u : ℂ} (hu : ‖u‖ = 1) (a b : ℂ) : elmW (conj u * a) (conj u * b) = elmW a b := by
  rw [elmW_eq, elmW_eq]
  have := elm_conj_mul hu
  congr 1
  simp only [map_mul, Complex.conj_conj]
  linear_combination (conj a * b) * this

/-- Local defining function of a leaf ending at `z` in the direction `u`. -/
private theorem elm_end (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (z u : ℂ) (hu : ‖u‖ = 1) (hX0 : X z = 0) (ν : ℝ)
    (hν : ν ≠ 0) (hA1 : fderiv ℝ X z u = (ν : ℂ) * u)
    (hl : 0 < (conj u * fderiv ℝ X z (Complex.I * u)).im) (a : ℝ) (ha : a * ν < 0)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ ((a : ℂ) * X (σ t)) t) (hσ0 : Tendsto σ atTop (𝓝 z))
    (hne : ∀ t, σ t ≠ z)
    (hdir : ∀ δ > 0, ∀ᶠ t in atTop, |(conj u * (σ t - z)).im| ≤ δ * (conj u * (σ t - z)).re) :
    ∃ F : ℂ → ℝ, ContDiff ℝ 1 F ∧ F z = 0 ∧ fderiv ℝ F z ≠ 0 ∧
      (∀ᶠ t in atTop, F (σ t) = 0 ∧ 0 < (conj u * (σ t - z)).re ∧
        fderiv ℝ F (σ t) (Complex.I * X (σ t)) < 0) ∧
      ∀ᶠ p in 𝓝 z, p = z ∨ (∃ t, p = σ t) ∨ (0 < (conj u * (p - z)).re ∧ ElmStrong X F p) ∨
        ((conj u * (p - z)).re ≤ 0 ∧ ¬ ElmBad X F p) := by
  have huu := elm_conj_mul hu
  have hu0 : conj u ≠ 0 := fun h => by simp [h] at huu
  set L : ℂ → ℂ := fun p => conj u * (p - z) with hL
  set M : ℂ → ℂ := fun w => z + u * w with hM
  have hML : ∀ p, M (L p) = p := fun p => by
    simp only [hL, hM]; linear_combination (p - z) * huu
  have hLd : ∀ p, HasFDerivAt L ((ContinuousLinearMap.mul ℝ ℂ) (conj u)) p := fun p =>
    ((ContinuousLinearMap.mul ℝ ℂ (conj u)).hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const z)
  have hMd : ∀ w, HasFDerivAt M ((ContinuousLinearMap.mul ℝ ℂ) u) w := fun w =>
    ((ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt).const_add z
  have hLs : ContDiff ℝ 1 L := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hMs : ContDiff ℝ 1 M := contDiff_const.add (contDiff_const.mul contDiff_id)
  set Y : ℂ → ℂ := fun w => conj u * X (M w) with hY
  have hYs : ContDiff ℝ 1 Y := contDiff_const.mul (hX.comp hMs)
  have hYL : ∀ p, Y (L p) = conj u * X p := fun p => by simp only [hY, hML]
  have hM0 : M 0 = z := by simp [hM]
  have hYd : ∀ w, fderiv ℝ Y 0 w = conj u * fderiv ℝ X z (u * w) := by
    intro w
    have h1 : HasFDerivAt X (fderiv ℝ X z) (M 0) := by
      rw [hM0]; exact (hX.differentiable one_ne_zero z).hasFDerivAt
    have h2 := (ContinuousLinearMap.mul ℝ ℂ (conj u)).hasFDerivAt.comp (0 : ℂ) (h1.comp (0 : ℂ) (hMd 0))
    have h3 : fderiv ℝ Y 0 = _ := h2.fderiv
    rw [h3]; simp
  obtain ⟨G, hG, hG0, hGd, hGσ, hGn⟩ := elm_end_normal Y hYs (by simp [hY, hM0, hX0]) ν hν
    (by rw [hYd, mul_one, hA1]; linear_combination (ν : ℂ) * huu)
    (by rw [hYd, mul_comm u]; exact hl) a ha (fun t => L (σ t))
    (fun t => by
      have := (hLd (σ t)).comp_hasDerivAt t (hσ t)
      have e : (a : ℂ) * Y (L (σ t)) = (ContinuousLinearMap.mul ℝ ℂ (conj u)) ((a : ℂ) * X (σ t)) := by
        rw [hYL, ContinuousLinearMap.mul_apply']; ring
      rw [e]; exact this)
    (by
      have : Tendsto L (𝓝 z) (𝓝 (L z)) := hLs.continuous.tendsto z
      rw [show L z = 0 by simp [hL]] at this
      exact this.comp hσ0)
    (fun t h => hne t (by have := congrArg M h; rwa [hML, hM0] at this)) hdir
  have hd : ∀ p w, fderiv ℝ (G ∘ L) p w = fderiv ℝ G (L p) (conj u * w) := by
    intro p w
    rw [((hG.differentiable one_ne_zero (L p)).hasFDerivAt.comp p (hLd p)).fderiv]
    simp
  have hLz : L z = 0 := by simp [hL]
  refine ⟨G ∘ L, hG.comp hLs, by simp [hLz, hG0], fun h => ?_, ?_, ?_⟩
  · have h1 := hd z (Complex.I * u)
    rw [h, hLz, show conj u * (Complex.I * u) = Complex.I by linear_combination Complex.I * huu] at h1
    rw [← h1] at hGd
    simp at hGd
  · filter_upwards [hGσ, hdir 1 one_pos] with t h1 h2
    refine ⟨h1.1, ?_, ?_⟩
    · refine lt_of_le_of_ne (by linarith [abs_nonneg (conj u * (σ t - z)).im]) fun h3 => hne t ?_
      rw [← h3, mul_zero] at h2
      have h4 : conj u * (σ t - z) = 0 := Complex.ext h3.symm (abs_nonpos_iff.1 h2)
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hu0)
    · rw [hd]
      have h3 := h1.2
      rw [hYL] at h3
      rwa [show conj u * (Complex.I * X (σ t)) = Complex.I * (conj u * X (σ t)) by ring]
  · have hc : Tendsto L (𝓝 z) (𝓝 0) := by
      have := hLs.continuous.tendsto z
      rwa [hLz] at this
    filter_upwards [hc.eventually hGn] with p hp
    rcases hp with h | ⟨t, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; have := congrArg M h; rwa [hML, hM0] at this
    · right; left; refine ⟨t, ?_⟩
      have := congrArg M h; rwa [hML, hML] at this
    · right; right; left
      refine ⟨h1, ?_⟩
      unfold ElmStrong at h2 ⊢
      rw [hd, ← hYL]; exact h2
    · right; right; right
      refine ⟨h1, fun ⟨c, hc, h3⟩ => h2 ⟨c, hc, fun w => ?_⟩⟩
      have h4 := h3 (u * w)
      rw [hd] at h4
      have e1 : conj u * (u * w) = w := by linear_combination w * huu
      rw [e1] at h4
      rw [hYL, ← h4]
      conv_lhs => rw [← e1]
      rw [elmW_rot hu]

/-- The real linear algebra of a planar map at a unit vector. -/
private theorem elm_trace (A : ℂ →L[ℝ] ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    (conj u * A u).re + (conj u * A (Complex.I * u)).im = (A 1).re + (A Complex.I).im := by
  have h1 : A u = u.re • A 1 + u.im • A Complex.I := by
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have h2 : A (Complex.I * u) = (-u.im) • A 1 + u.re • A Complex.I := by
    conv_lhs => rw [show Complex.I * u = (-u.im) • (1 : ℂ) + u.re • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have h3 : u.re * u.re + u.im * u.im = 1 := by
    have := Complex.normSq_eq_norm_sq u
    rw [hu, Complex.normSq_apply] at this; linarith
  rw [h1, h2]
  simp
  linear_combination ((A 1).re + (A Complex.I).im) * h3

/-- The contracting direction of a planar saddle. -/
private theorem elm_saddle_dir (A : ℂ →L[ℝ] ℂ)
    (hdet : (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re < 0) :
    ∃ (u : ℂ) (ν : ℝ), ‖u‖ = 1 ∧ ν < 0 ∧ A u = (ν : ℂ) * u ∧ 0 < (conj u * A (Complex.I * u)).im := by
  set p := (A 1).re with hp
  set q := (A Complex.I).re with hq
  set r := (A 1).im with hr
  set s := (A Complex.I).im with hs
  set D := (p + s) ^ 2 - 4 * (p * s - r * q) with hD
  have hD0 : (p + s) ^ 2 < D := by rw [hD]; linarith
  have hDp : 0 < D := lt_of_le_of_lt (sq_nonneg _) hD0
  have hsq := Real.sq_sqrt hDp.le
  have hsqn := Real.sqrt_nonneg D
  have habs : |p + s| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD0
  have h12 := abs_lt.1 habs
  set ν := (p + s - Real.sqrt D) / 2 with hν
  have hν0 : ν < 0 := by rw [hν]; linarith [h12.2]
  have hchar : (p - ν) * (s - ν) = r * q := by rw [hν]; nlinarith
  have hA : ∀ w : ℂ, A w = ((w.re * p + w.im * q : ℝ) : ℂ) + ((w.re * r + w.im * s : ℝ) : ℂ) * Complex.I := by
    intro w
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [hp, hq, hr, hs]
  obtain ⟨w, hw, hAw⟩ : ∃ w : ℂ, w ≠ 0 ∧ A w = (ν : ℂ) * w := by
    by_cases h : q = 0 ∧ p - ν = 0
    · -- the vector `(s - ν, -r)` or `(1, 0)`
      by_cases h' : s - ν = 0 ∧ r = 0
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [hA]
        apply Complex.ext
        · simp; linarith [h.2]
        · simp [h'.2]
      · refine ⟨⟨s - ν, -r⟩, fun h0 => h' ⟨congrArg Complex.re h0, by
          have := congrArg Complex.im h0; simpa using this⟩, ?_⟩
        rw [hA]
        apply Complex.ext
        · simp; rw [h.1]; linear_combination (s - ν) * h.2
        · simp; ring
    · refine ⟨⟨q, ν - p⟩, fun h0 => h ⟨congrArg Complex.re h0, by
        have := congrArg Complex.im h0; simp only [Complex.zero_im] at this; linarith⟩, ?_⟩
      rw [hA]
      apply Complex.ext
      · simp; ring
      · simp; linear_combination -hchar
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hun : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  have hAu : A ((‖w‖⁻¹ : ℝ) • w) = (ν : ℂ) * ((‖w‖⁻¹ : ℝ) • w) := by
    rw [map_smul, hAw]; simp only [Complex.real_smul]; ring
  refine ⟨(‖w‖⁻¹ : ℝ) • w, ν, hun, hν0, hAu, ?_⟩
  have h3 := elm_trace A hun
  rw [hAu, show conj ((‖w‖⁻¹ : ℝ) • w) * ((ν : ℂ) * ((‖w‖⁻¹ : ℝ) • w)) = (ν : ℂ) by
    linear_combination (ν : ℂ) * elm_conj_mul hun, Complex.ofReal_re] at h3
  have : ν + (conj ((‖w‖⁻¹ : ℝ) • w) * A (Complex.I * ((‖w‖⁻¹ : ℝ) • w))).im = p + s := h3
  rw [hν] at this
  linarith [h12.1]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff ComplexConjugate

/-- A solution tending to a saddle is asymptotic to the contracting line; normalized form. -/
private theorem elm_cone_normal (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hX0 : X 0 = 0) (ν : ℝ) (hν : ν < 0)
    (hA1 : fderiv ℝ X 0 1 = (ν : ℂ)) (hl : 0 < (fderiv ℝ X 0 Complex.I).im)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσ0 : Tendsto σ atTop (𝓝 0))
    (hne : ∀ t, σ t ≠ 0) :
    (∀ δ > 0, ∀ᶠ t in atTop, |(σ t).im| ≤ δ * (σ t).re) ∨
      (∀ δ > 0, ∀ᶠ t in atTop, |(σ t).im| ≤ δ * -(σ t).re) := by
  set A := fderiv ℝ X 0 with hA
  set l := (A Complex.I).im with hl'
  set κ := (A Complex.I).re with hκ
  have hAw : ∀ w : ℂ, (A w).re = ν * w.re + κ * w.im ∧ (A w).im = l * w.im := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have : A w = w.re • (ν : ℂ) + w.im • A Complex.I := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, hA1]
    rw [this]
    constructor
    · simp [hκ]; ring
    · simp [hl']; ring
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  -- the cone condition for small apertures
  have hcone : ∃ δ₀ > 0, ∀ δ > 0, δ ≤ δ₀ → ∀ᶠ t in atTop, |(σ t).im| < δ * |(σ t).re| := by
    refine ⟨min 1 (-ν * l / (4 * (κ ^ 2 + 1))), lt_min one_pos (div_pos (mul_pos (by linarith) hl) (by positivity)),
      fun δ hδ hδ₀ => ?_⟩
    have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
    have hδ2 : δ * (4 * (κ ^ 2 + 1)) ≤ -ν * l := by
      rw [← le_div_iff₀ (by positivity)]; exact hδ₀.trans (min_le_right _ _)
    set ε := min (l / 16) (δ ^ 2 * -ν / 16) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (div_pos (mul_pos (by positivity) (by linarith)) (by norm_num))
    have hε1 : ε ≤ l / 16 := min_le_left _ _
    have hε2 : ε ≤ δ ^ 2 * -ν / 16 := min_le_right _ _
    have h := (hX.differentiable one_ne_zero 0).hasFDerivAt
    have h2 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h).def hε0
    simp only [zero_add, hX0, sub_zero] at h2
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hσ0.eventually h2)
    set P : ℝ → ℝ := fun t => (σ t).im ^ 2 - δ ^ 2 * (σ t).re ^ 2 with hP
    have hdre : ∀ t, HasDerivAt (fun t => (σ t).re) (X (σ t)).re t := fun t => 
      (Complex.reCLM.hasFDerivAt (x := _)).comp_hasDerivAt t (hσ t)
    have hdim : ∀ t, HasDerivAt (fun t => (σ t).im) (X (σ t)).im t := fun t => 
      (Complex.imCLM.hasFDerivAt (x := _)).comp_hasDerivAt t (hσ t)
    have hPd : ∀ t, HasDerivAt P (2 * ((σ t).im * (X (σ t)).im - δ ^ 2 * ((σ t).re * (X (σ t)).re))) t := by
      intro t
      have e : P = fun t => (σ t).im * (σ t).im - δ ^ 2 * ((σ t).re * (σ t).re) := by
        funext t; simp only [hP]; ring
      rw [e]
      have h3 : HasDerivAt (fun t => (σ t).im * (σ t).im - δ ^ 2 * ((σ t).re * (σ t).re))
          (((X (σ t)).im * (σ t).im + (σ t).im * (X (σ t)).im) -
            δ ^ 2 * ((X (σ t)).re * (σ t).re + (σ t).re * (X (σ t)).re)) t :=
        ((hdim t).mul (hdim t)).sub (((hdre t).mul (hdre t)).const_mul (δ ^ 2))
      exact h3.congr_deriv (by ring)
    have hPpos : ∀ t ≥ T, 0 < 2 * ((σ t).im * (X (σ t)).im - δ ^ 2 * ((σ t).re * (X (σ t)).re)) := by
      intro t ht
      have h3 := hT t ht
      set w := σ t with hw
      have h4 := (Complex.abs_re_le_norm _).trans h3
      have h5 := (Complex.abs_im_le_norm _).trans h3
      rw [Complex.sub_re, (hAw w).1] at h4
      rw [Complex.sub_im, (hAw w).2] at h5
      set e₂ := (X w).re - (ν * w.re + κ * w.im) with he₂
      set e₁ := (X w).im - l * w.im with he₁
      have hre : (X w).re = ν * w.re + κ * w.im + e₂ := by rw [he₂]; ring
      have him : (X w).im = l * w.im + e₁ := by rw [he₁]; ring
      have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hn0 : 0 < ‖w‖ := norm_pos_iff.2 (hne t)
      have b1 : |w.im * e₁| ≤ ε * ‖w‖ ^ 2 := by
        rw [abs_mul]
        calc |w.im| * |e₁| ≤ ‖w‖ * (ε * ‖w‖) :=
              mul_le_mul (Complex.abs_im_le_norm w) h5 (abs_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      have b2 : |w.re * e₂| ≤ ε * ‖w‖ ^ 2 := by
        rw [abs_mul]
        calc |w.re| * |e₂| ≤ ‖w‖ * (ε * ‖w‖) :=
              mul_le_mul (Complex.abs_re_le_norm w) h4 (abs_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      have b3 : δ ^ 2 * (w.re * e₂) ≤ ε * ‖w‖ ^ 2 := by
        have h6 : δ ^ 2 ≤ 1 := by nlinarith
        have h7 := (le_abs_self _).trans b2
        have h8 : 0 ≤ ε * ‖w‖ ^ 2 := by positivity
        nlinarith [sq_nonneg δ]
      have b4 := (abs_le.1 b1).1
      -- the mixed term
      have b5 : δ ^ 2 * (κ * (w.re * w.im)) ≤ l / 4 * w.im ^ 2 + δ ^ 2 * -ν / 4 * w.re ^ 2 := by
        have h6 : δ ^ 2 * κ ^ 2 ≤ -ν * l / 4 := by
          have g1 : δ ^ 2 ≤ δ := by nlinarith
          have g2 := mul_le_mul_of_nonneg_right g1 (sq_nonneg κ)
          linarith
        have h7 : 0 ≤ (l / 2 * w.im - δ ^ 2 * κ * w.re) ^ 2 := sq_nonneg _
        have h8 : δ ^ 2 * (δ ^ 2 * κ ^ 2) * w.re ^ 2 ≤ δ ^ 2 * (-ν * l / 4) * w.re ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)) (sq_nonneg _)
        have h9 : l * (δ ^ 2 * (κ * (w.re * w.im))) ≤ l * (l / 4 * w.im ^ 2 + δ ^ 2 * -ν / 4 * w.re ^ 2) := by
          nlinarith
        exact le_of_mul_le_mul_left h9 hl
      have b6 : ε * ‖w‖ ^ 2 ≤ l / 16 * w.im ^ 2 + δ ^ 2 * -ν / 16 * w.re ^ 2 := by
        rw [hn, mul_add]
        have := mul_le_mul_of_nonneg_right hε1 (sq_nonneg w.im)
        have := mul_le_mul_of_nonneg_right hε2 (sq_nonneg w.re)
        linarith
      have b7 : 0 < ε * ‖w‖ ^ 2 := by positivity
      have e : w.im * (X w).im - δ ^ 2 * (w.re * (X w).re) =
          l * w.im ^ 2 + δ ^ 2 * -ν * w.re ^ 2 + w.im * e₁ - δ ^ 2 * (κ * (w.re * w.im)) -
            δ ^ 2 * (w.re * e₂) := by rw [hre, him]; ring
      rw [e]
      have b8 : 0 ≤ l * w.im ^ 2 := by positivity
      have b9 : 0 ≤ δ ^ 2 * -ν * w.re ^ 2 := mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
      linarith
    have hPm : StrictMonoOn P (Ici T) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici T)
        (fun t _ => (hPd t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hPd t).deriv]; exact hPpos t (le_of_lt ht)
    have hP0 : Tendsto P atTop (𝓝 0) := by
      have h3 : Continuous fun w : ℂ => w.im ^ 2 - δ ^ 2 * w.re ^ 2 := by fun_prop
      have h4 : Tendsto P atTop (𝓝 ((0 : ℂ).im ^ 2 - δ ^ 2 * (0 : ℂ).re ^ 2)) := (h3.tendsto 0).comp hσ0
      have h5 : (0 : ℂ).im ^ 2 - δ ^ 2 * (0 : ℂ).re ^ 2 = 0 := by simp
      rwa [h5] at h4
    filter_upwards [eventually_ge_atTop T] with t ht
    have h3 : P t < 0 := by
      have h4 : P t < P (t + 1) := hPm (show T ≤ t from ht) (show T ≤ t + 1 by linarith) (by linarith)
      refine h4.trans_le (ge_of_tendsto hP0 ?_)
      filter_upwards [eventually_ge_atTop (t + 1)] with s hs
      exact hPm.monotoneOn (show T ≤ t + 1 by linarith) (show T ≤ s by linarith) hs
    have h5 : (σ t).im ^ 2 < (δ * (σ t).re) ^ 2 := by simp only [hP] at h3; rw [mul_pow]; linarith
    have h6 := sq_lt_sq.1 h5
    rwa [abs_mul, abs_of_pos hδ] at h6
  obtain ⟨δ₀, hδ₀, hc⟩ := hcone
  have hall : ∀ δ > 0, ∀ᶠ t in atTop, |(σ t).im| ≤ δ * |(σ t).re| := by
    intro δ hδ
    filter_upwards [hc (min δ δ₀) (lt_min hδ hδ₀) (min_le_right _ _)] with t ht
    exact ht.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc δ₀ hδ₀ le_rfl)
  have hre : ∀ t ≥ T, (σ t).re ≠ 0 := by
    intro t ht h
    have := hT t ht
    rw [h, abs_zero, mul_zero] at this
    exact absurd this (not_lt.2 (abs_nonneg _))
  have hcr : ContinuousOn (fun t => (σ t).re) (Ici T) := (Complex.continuous_re.comp hσc).continuousOn
  rcases lt_or_gt_of_ne (hre T le_rfl) with h | h
  · right
    intro δ hδ
    filter_upwards [hall δ hδ, eventually_ge_atTop T] with t h1 h2
    have : (σ t).re < 0 := by
      by_contra hcon
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h2 (hcr.mono Icc_subset_Ici_self) ⟨h.le, not_lt.1 hcon⟩
      exact hre s hs.1 hs0
    rwa [abs_of_neg this] at h1
  · left
    intro δ hδ
    filter_upwards [hall δ hδ, eventually_ge_atTop T] with t h1 h2
    have : 0 < (σ t).re := by
      by_contra hcon
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h2 (hcr.mono Icc_subset_Ici_self) ⟨not_lt.1 hcon, h.le⟩
      exact hre s hs.1 hs0
    rwa [abs_of_pos this] at h1

/-- A solution issuing from a zero with scalar linear part has a limiting direction. -/
private theorem elm_node_dir (X : ℂ → ℂ) (hX : ContDiff ℝ 2 X) (z : ℂ) (hX0 : X z = 0) (c : ℝ) (hc : 0 < c)
    (hA : fderiv ℝ X z = c • ContinuousLinearMap.id ℝ ℂ)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσ0 : Tendsto σ atBot (𝓝 z))
    (hne : ∀ t, σ t ≠ z) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ∀ δ > 0, ∀ᶠ t in atBot, |(conj u * (σ t - z)).im| ≤ δ * (conj u * (σ t - z)).re := by
  -- a quadratic bound for the remainder
  obtain ⟨M, r, hM, hr, hR⟩ : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ p ∈ ball z r,
      ‖X p - (c : ℂ) * (p - z)‖ ≤ M * ‖p - z‖ ^ 2 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ X) z := (hX.fderiv_right (m := 1) (by norm_num)).contDiffAt
    obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨K + 1, r, by positivity, hr, fun p hp => ?_⟩
    have h2 : ∀ q ∈ closedBall z ‖p - z‖, ‖fderiv ℝ X q - fderiv ℝ X z‖ ≤ K * ‖p - z‖ := by
      intro q hq
      have h3 : ‖q - z‖ ≤ ‖p - z‖ := by simpa [dist_eq_norm] using hq
      have hq' : q ∈ ball z r := by
        rw [mem_ball, dist_eq_norm] at hp ⊢; linarith
      have := hK.dist_le_mul q (hrt hq') z (hrt (mem_ball_self hr))
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left h3 K.2)
    have h4 := (convex_closedBall z ‖p - z‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun q _ => hX.differentiable (by norm_num) q) h2 (mem_closedBall_self (norm_nonneg _))
      (show p ∈ closedBall z ‖p - z‖ by simp [dist_eq_norm])
    rw [hX0, sub_zero, hA] at h4
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul] at h4
    nlinarith [sq_nonneg ‖p - z‖]
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hσ0.eventually
    (ball_mem_nhds z (lt_min hr (show 0 < c / (2 * M) by positivity))))
  set w : ℝ → ℂ := fun t => σ t - z with hw
  have hw0 : ∀ t, w t ≠ 0 := fun t => sub_ne_zero.2 (hne t)
  have hwd : ∀ t, HasDerivAt w (X (σ t)) t := fun t => (hσ t).sub_const z
  set R : ℝ → ℂ := fun t => X (σ t) - (c : ℂ) * w t with hRd
  have hRb : ∀ t ≤ T, ‖R t‖ ≤ M * ‖w t‖ ^ 2 ∧ M * ‖w t‖ ≤ c / 2 := by
    intro t ht
    have h1 := hT t ht
    refine ⟨hR _ (ball_subset_ball (min_le_left _ _) h1), ?_⟩
    have h2 : ‖w t‖ < c / (2 * M) := by
      have := h1.trans_le (min_le_right _ _); rwa [dist_eq_norm] at this
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  -- derivative of the norm
  set g : ℝ → ℝ := fun t => ((w t).re * (X (σ t)).re + (w t).im * (X (σ t)).im) / ‖w t‖ with hg
  have hnd : ∀ t, HasDerivAt (fun t => ‖w t‖) (g t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (w t).re) (X (σ t)).re t := 
      (Complex.reCLM.hasFDerivAt (x := _)).comp_hasDerivAt t (hwd t)
    have h2 : HasDerivAt (fun t => (w t).im) (X (σ t)).im t := 
      (Complex.imCLM.hasFDerivAt (x := _)).comp_hasDerivAt t (hwd t)
    have h3 := (h1.mul h1).add (h2.mul h2)
    have h4 : (w t).re * (w t).re + (w t).im * (w t).im ≠ 0 := by
      rw [← Complex.normSq_apply]; exact (Complex.normSq_pos.2 (hw0 t)).ne'
    have h5 : HasDerivAt (fun t => Real.sqrt ((w t).re * (w t).re + (w t).im * (w t).im))
        ((((X (σ t)).re * (w t).re + (w t).re * (X (σ t)).re) + ((X (σ t)).im * (w t).im + (w t).im * (X (σ t)).im)) /
          (2 * Real.sqrt ((w t).re * (w t).re + (w t).im * (w t).im))) t := h3.sqrt h4
    have h6 : ∀ t, ‖w t‖ = Real.sqrt ((w t).re * (w t).re + (w t).im * (w t).im) := fun t => by
      rw [Complex.norm_def, Complex.normSq_apply]
    have h7 : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 (hw0 t)
    rw [show (fun t => ‖w t‖) = _ from funext h6]
    refine h5.congr_deriv ?_
    rw [← h6 t]
    change _ = ((w t).re * (X (σ t)).re + (w t).im * (X (σ t)).im) / ‖w t‖
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero h7) h7]
    ring
  have hge : ∀ t, g t = c * ‖w t‖ + ((w t).re * (R t).re + (w t).im * (R t).im) / ‖w t‖ := by
    intro t
    have h1 : ‖w t‖ ≠ 0 := norm_ne_zero_iff.2 (hw0 t)
    have h2 : ‖w t‖ * ‖w t‖ = (w t).re * (w t).re + (w t).im * (w t).im := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; ring
    simp only [hg, hRd]
    rw [eq_comm, ← sub_eq_zero]
    field_simp
    simp
    linear_combination c * h2
  have hinn : ∀ t, |((w t).re * (R t).re + (w t).im * (R t).im) / ‖w t‖| ≤ ‖R t‖ := by
    intro t
    have h1 : 0 < ‖w t‖ := norm_pos_iff.2 (hw0 t)
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    have h2 : (w t).re * (R t).re + (w t).im * (R t).im = (conj (w t) * R t).re := by simp
    rw [h2]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, mul_comm]
  set v : ℝ → ℂ := fun t => ((‖w t‖ : ℝ) : ℂ)⁻¹ * w t with hv
  have hwv : ∀ t, w t = ((‖w t‖ : ℝ) : ℂ) * v t := fun t => by
    have : ((‖w t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hw0 t)
    simp only [hv]; field_simp
  have hvn : ∀ t, ‖v t‖ = 1 := fun t => by
    simp only [hv]
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 t))]
  set v' : ℝ → ℂ := fun t => ((‖w t‖ : ℝ) : ℂ)⁻¹ * (X (σ t) - (g t : ℂ) * v t) with hv'
  have hvd : ∀ t, HasDerivAt v (v' t) t := by
    intro t
    have h1 : ((‖w t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hw0 t)
    have h2 : HasDerivAt v (-(g t : ℂ) / ((‖w t‖ : ℝ) : ℂ) ^ 2 * w t + ((‖w t‖ : ℝ) : ℂ)⁻¹ * X (σ t)) t :=
      ((hnd t).ofReal_comp.inv h1).mul (hwd t)
    refine h2.congr_deriv ?_
    change _ = ((‖w t‖ : ℝ) : ℂ)⁻¹ * (X (σ t) - (g t : ℂ) * (((‖w t‖ : ℝ) : ℂ)⁻¹ * w t))
    generalize ((‖w t‖ : ℝ) : ℂ) = n at h1
    generalize w t = a
    generalize X (σ t) = b
    generalize (g t : ℂ) = d
    field_simp
    ring
  have hvb : ∀ t ≤ T, ‖v' t‖ ≤ 4 * M / c * g t := by
    intro t ht
    obtain ⟨b1, b2⟩ := hRb t ht
    have h1 : 0 < ‖w t‖ := norm_pos_iff.2 (hw0 t)
    have h2 := abs_le.1 (hinn t)
    have h3 : c / 2 * ‖w t‖ ≤ g t := by rw [hge]; nlinarith [h2.1]
    set q := ((w t).re * (R t).re + (w t).im * (R t).im) / ‖w t‖ with hq
    have h4 : X (σ t) - (g t : ℂ) * v t = R t - (q : ℂ) * v t := by
      have key : ∀ x a b n d : ℂ, a = n * b → x - ((c : ℂ) * n + d) * b = x - (c : ℂ) * a - d * b := by
        rintro x a b n d rfl; ring
      rw [hge, Complex.ofReal_add, Complex.ofReal_mul]
      exact key _ _ _ _ _ (hwv t)
    have h5 : ‖R t - (q : ℂ) * v t‖ ≤ 2 * (M * ‖w t‖ ^ 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hvn, Complex.norm_real, Real.norm_eq_abs]
      linarith [hinn t]
    simp only [hv']
    rw [h4, norm_mul, norm_inv, Complex.norm_real, norm_norm]
    have h6 : ‖w t‖⁻¹ * ‖R t - (q : ℂ) * v t‖ ≤ 2 * M * ‖w t‖ := by
      rw [inv_mul_le_iff₀ h1]; nlinarith
    refine h6.trans ?_
    have h7 : 4 * M / c * (c / 2 * ‖w t‖) = 2 * M * ‖w t‖ := by field_simp; ring
    rw [← h7]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hosc : ∀ s t, s ≤ t → t ≤ T → ‖v t - v s‖ ≤ 4 * M / c * (‖w t‖ - ‖w s‖) := by
    intro s t hst ht
    have hB : ∀ x, HasDerivAt (fun x => 4 * M / c * (‖w x‖ - ‖w s‖)) (4 * M / c * g x) x := fun x =>
      ((hnd x).sub_const _).const_mul _
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x => v x - v s) (f' := v')
      (a := s) (b := t) (fun x _ => ((hvd x).sub_const _).continuousAt.continuousWithinAt)
      (fun x _ => ((hvd x).sub_const _).hasDerivWithinAt) (by simp) hB
      (fun x hx => hvb x (hx.2.le.trans ht))
    exact this (right_mem_Icc.2 hst)
  have hwlim : Tendsto (fun t => ‖w t‖) atBot (𝓝 0) := by
    have := (hσ0.sub_const z).norm
    simpa using this
  have hcau : CauchySeq fun t : ℝᵒᵈ => v (OrderDual.ofDual t) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have h1 : ∀ᶠ t in atBot, 4 * M / c * ‖w t‖ < ε := by
      have := hwlim.const_mul (4 * M / c)
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hε)
    obtain ⟨T', hT'⟩ := eventually_atBot.1 (h1.and (eventually_le_atBot T))
    refine ⟨OrderDual.toDual T', fun s hs => ?_⟩
    have hs' : OrderDual.ofDual s ≤ T' := hs
    have h2 := hosc _ _ hs' (hT' T' le_rfl).2
    rw [dist_comm, dist_eq_norm]
    refine h2.trans_lt (lt_of_le_of_lt ?_ (hT' T' le_rfl).1)
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (w (OrderDual.ofDual s))]) (by positivity)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcau
  have hu' : Tendsto v atBot (𝓝 u) := hu
  have hun : ‖u‖ = 1 := by
    refine tendsto_nhds_unique hu'.norm ?_
    simp only [hvn]; exact tendsto_const_nhds
  refine ⟨u, hun, fun δ hδ => ?_⟩
  have h1 : Tendsto (fun t => conj u * v t) atBot (𝓝 1) := by
    have := hu'.const_mul (conj u)
    rwa [elm_conj_mul hun] at this
  have h2 : ∀ᶠ y in 𝓝 (1 : ℂ), |y.im| < δ * y.re := by
    have h3 : Continuous fun y : ℂ => |y.im| := Complex.continuous_im.abs
    have h4 : Continuous fun y : ℂ => δ * y.re := continuous_const.mul Complex.continuous_re
    exact h3.continuousAt.eventually_lt h4.continuousAt (by simpa using hδ)
  filter_upwards [h1.eventually h2] with t ht
  have h5 : conj u * (σ t - z) = ((‖w t‖ : ℝ) : ℂ) * (conj u * v t) := by
    have := hwv t
    simp only [hw] at this ⊢
    linear_combination (conj u) * this
  rw [h5, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (w t)]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff ComplexConjugate

private theorem elm_two_le : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The divergence of a planar field. -/
private noncomputable def elmDiv (X : ℂ → ℂ) (p : ℂ) : ℝ :=
  (fderiv ℝ X p 1).re + (fderiv ℝ X p Complex.I).im

private theorem elm_decomp (w : ℂ) : w = w.re • (1 : ℂ) + w.im • Complex.I := by
  apply Complex.ext <;> simp

private theorem elm_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) : A w = w.re • A 1 + w.im • A Complex.I := by
  conv_lhs => rw [elm_decomp w]
  rw [map_add, map_smul, map_smul]

/-- `ω(Aa, Ab) = det A · ω(a, b)`. -/
private theorem elmW_map (A : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    elmW (A a) (A b) = elmW (A 1) (A Complex.I) * elmW a b := by
  rw [elm_apply A a, elm_apply A b]
  simp [elmW]
  ring

/-- `ω(Aa, b) + ω(a, Ab) = tr A · ω(a, b)`. -/
private theorem elmW_trace (A : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    elmW (A a) b + elmW a (A b) = ((A 1).re + (A Complex.I).im) * elmW a b := by
  rw [elm_apply A a, elm_apply A b]
  simp [elmW]
  ring

private theorem elmW_zero_right {a : ℂ} (h : ∀ w, elmW a w = 0) : a = 0 := by
  have h1 := h 1
  have h2 := h Complex.I
  simp [elmW] at h1 h2
  exact Complex.ext h2 h1

private theorem elmStrong_not_bad {X : ℂ → ℂ} {F : ℂ → ℝ} {p : ℂ} (h : ElmStrong X F p) : ¬ ElmBad X F p := by
  rintro ⟨c, -, hb⟩
  have h0 : fderiv ℝ F p (X p) ≠ 0 := by
    rcases h with h | h
    · exact h.2.ne'
    · exact h.2.ne
  have h1 := hb (X p)
  have h2 : elmW (X p) (X p) = 0 := by simp [elmW]; ring
  rw [h2, eq_comm, neg_eq_zero] at h1
  have hc : c = 0 := (mul_eq_zero.1 h1).resolve_right h0
  have h3 : X p = 0 := elmW_zero_right fun w => by rw [hb w, hc]; simp
  rw [h3, map_zero] at h0
  exact h0 rfl

/-- The Jacobian of a map preserving a field changes along it by the difference of divergences. -/
private theorem elm_div_flow (X φ : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hφ : ContDiff ℝ ∞ φ)
    (hinv : ∀ p, fderiv ℝ φ p (X p) = X (φ p)) (p : ℂ) :
    fderiv ℝ (fun p => elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I)) p (X p) +
        elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I) * elmDiv X p =
      elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I) * elmDiv X (φ p) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (m := ∞) le_rfl
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) p) p :=
    (hd.differentiable (by simp) p).hasFDerivAt
  set H := fderiv ℝ (fderiv ℝ φ) p with hH
  set P := fderiv ℝ φ p with hP
  set A := fderiv ℝ X p with hA
  set Y := fderiv ℝ X (φ p) with hY
  have hXd : HasFDerivAt X A p := (hX.differentiable (by simp) p).hasFDerivAt
  have hsymm : ∀ v w, H v w = H w v := fun v w =>
    (hφ.contDiffAt.isSymmSndFDerivAt (by simp; exact elm_two_le)) v w
  have h3 : ∀ v, H (X p) v = Y (P v) - P (A v) := by
    intro v
    have h4 := h2.clm_apply hXd
    have h5 : HasFDerivAt (fun q => X (φ q)) (Y.comp P) p :=
      (hX.differentiable (by simp) (φ p)).hasFDerivAt.comp p (hφ.differentiable (by simp) p).hasFDerivAt
    have h6 : (fun q => fderiv ℝ φ q (X q)) = fun q => X (φ q) := funext hinv
    rw [h6] at h4
    have h7 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h4.unique h5)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h7
    rw [hsymm, ← h7, ← hP]
    abel
  have hev : ∀ v, HasFDerivAt (fun q => fderiv ℝ φ q v) (H.flip v) p := by
    intro v
    have := h2.clm_apply (hasFDerivAt_const v p)
    simpa using this
  have hre : ∀ v, HasFDerivAt (fun q => (fderiv ℝ φ q v).re) (Complex.reCLM.comp (H.flip v)) p := fun v =>
    Complex.reCLM.hasFDerivAt.comp p (hev v)
  have him : ∀ v, HasFDerivAt (fun q => (fderiv ℝ φ q v).im) (Complex.imCLM.comp (H.flip v)) p := fun v =>
    Complex.imCLM.hasFDerivAt.comp p (hev v)
  have hJ := ((hre 1).mul (him Complex.I)).sub ((him 1).mul (hre Complex.I))
  have hJ' : fderiv ℝ (fun p => elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I)) p (X p) =
      elmW (H (X p) 1) (P Complex.I) + elmW (P 1) (H (X p) Complex.I) := by
    have e : fderiv ℝ (fun p => elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I)) p = _ := hJ.fderiv
    rw [e]
    simp [elmW, hP]
    ring
  rw [hJ', h3, h3]
  have t1 := elmW_trace Y (P 1) (P Complex.I)
  have t2 : elmW (P (A 1)) (P Complex.I) + elmW (P 1) (P (A Complex.I)) =
      ((A 1).re + (A Complex.I).im) * elmW (P 1) (P Complex.I) := by
    rw [elmW_map P (A 1), elmW_map P 1 (A Complex.I)]
    simp [elmW]
    ring
  have sub1 : ∀ a b c : ℂ, elmW (a - b) c = elmW a c - elmW b c := fun a b c => by simp [elmW]; ring
  have sub2 : ∀ a b c : ℂ, elmW a (b - c) = elmW a b - elmW a c := fun a b c => by simp [elmW]; ring
  rw [sub1, sub2]
  simp only [elmDiv]
  linear_combination t1 - t2

/-- Functions vanishing on a regular curve and decreasing across it have the same sign on each side. -/
private theorem elm_side (γ : ℝ → ℂ) (γ' : ℝ → ℂ) (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (t : ℝ)
    (h0 : γ' t ≠ 0) (G₁ G₂ : ℂ → ℝ) (h₁ : ContDiff ℝ 1 G₁) (h₂ : ContDiff ℝ 1 G₂)
    (z₁ : ∀ᶠ s in 𝓝 t, G₁ (γ s) = 0) (z₂ : ∀ᶠ s in 𝓝 t, G₂ (γ s) = 0)
    (d₁ : fderiv ℝ G₁ (γ t) (Complex.I * γ' t) < 0) (d₂ : fderiv ℝ G₂ (γ t) (Complex.I * γ' t) < 0) :
    ∀ᶠ p in 𝓝 (γ t), p ∈ range γ ∨ (0 < G₁ p ∧ 0 < G₂ p) ∨ (G₁ p < 0 ∧ G₂ p < 0) := by
  set n := Complex.I * γ' t with hn
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.2
    ⟨fun s => (hγ s).differentiableAt, by rw [show deriv γ = γ' from funext fun s => (hγ s).deriv]; exact hγ'⟩
  set Ψ : ℂ → ℂ := fun h => γ (t + h.re) + (h.im : ℂ) * n with hΨ
  have hΨs : ContDiff ℝ 1 Ψ :=
    (hγ1.comp (contDiff_const.add Complex.reCLM.contDiff)).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)
  have hΨ0 : Ψ 0 = γ t := by simp [hΨ]
  let E : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.restrictScalars ℝ
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (γ' t) h0))
  have hEa : ∀ h : ℂ, E h = h * γ' t := fun h => rfl
  have hΨd : HasStrictFDerivAt Ψ (E : ℂ →L[ℝ] ℂ) 0 := by
    have h3 := hΨs.contDiffAt.hasStrictFDerivAt (x := (0 : ℂ)) one_ne_zero
    have h4 : fderiv ℝ Ψ 0 = (E : ℂ →L[ℝ] ℂ) := by
      have a1 : HasFDerivAt (fun h : ℂ => t + h.re) Complex.reCLM (0 : ℂ) :=
        Complex.reCLM.hasFDerivAt.const_add t
      have a2 : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (γ' t)) (t + (0 : ℂ).re) := by
        have := (hγ t).hasFDerivAt
        simpa using this
      have a3 : HasFDerivAt (fun h : ℂ => (h.im : ℂ) * n)
          ((Complex.ofRealCLM.comp Complex.imCLM).smulRight n) (0 : ℂ) := by
        have := ((Complex.ofRealCLM.comp Complex.imCLM).smulRight n).hasFDerivAt (x := (0 : ℂ))
        exact this
      have a4 : fderiv ℝ Ψ 0 = _ := ((a2.comp (0 : ℂ) a1).add a3).fderiv
      rw [a4]
      ext h
      rw [ContinuousLinearEquiv.coe_coe, hEa]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, hn]
      conv_rhs => rw [← Complex.re_add_im h]
      ring
    rwa [h4] at h3
  have hmap := hΨd.map_nhds_eq_of_equiv
  rw [hΨ0] at hmap
  have hneg : ∀ G : ℂ → ℝ, ContDiff ℝ 1 G → fderiv ℝ G (γ t) n < 0 → ∀ᶠ q in 𝓝 (γ t), fderiv ℝ G q n < 0 := by
    intro G hG hd
    have : ContinuousAt (fun q => fderiv ℝ G q n) (γ t) :=
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt
    exact this.eventually (gt_mem_nhds hd)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hneg G₁ h₁ d₁).and (hneg G₂ h₂ d₂))
  have hc1 : Tendsto (fun h : ℂ => t + h.re) (𝓝 0) (𝓝 t) := by
    have : Continuous fun h : ℂ => t + h.re := continuous_const.add Complex.continuous_re
    simpa using this.tendsto 0
  have hc2 : Tendsto Ψ (𝓝 0) (𝓝 (γ t)) := by simpa [hΨ0] using hΨs.continuous.tendsto 0
  have hc3 : Tendsto (fun h : ℂ => γ (t + h.re)) (𝓝 0) (𝓝 (γ t)) := (hγ t).continuousAt.tendsto.comp hc1
  rw [← hmap, eventually_map]
  filter_upwards [hc1.eventually z₁, hc1.eventually z₂, hc2.eventually (ball_mem_nhds _ hr),
    hc3.eventually (ball_mem_nhds _ hr)] with h e1 e2 e3 e4
  have key : ∀ G : ℂ → ℝ, ContDiff ℝ 1 G → G (γ (t + h.re)) = 0 → (∀ q ∈ ball (γ t) r, fderiv ℝ G q n < 0) →
      ∃ d < 0, G (Ψ h) = h.im * d := by
    intro G hG hz hd
    obtain ⟨q, hq, hqe⟩ := domain_mvt (f := G) (f' := fderiv ℝ G) (s := ball (γ t) r)
      (fun x _ => (hG.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) (convex_ball _ _) e4 e3
    refine ⟨_, hd q ((convex_ball _ _).segment_subset e4 e3 hq), ?_⟩
    rw [hz, sub_zero] at hqe
    rw [hqe]
    have : Ψ h - γ (t + h.re) = h.im • n := by simp [hΨ]
    rw [this, map_smul, smul_eq_mul]
  obtain ⟨a, ha, ha'⟩ := key G₁ h₁ e1 fun q hq => (hball q hq).1
  obtain ⟨b, hb, hb'⟩ := key G₂ h₂ e2 fun q hq => (hball q hq).2
  rw [ha', hb']
  rcases lt_trichotomy h.im 0 with h5 | h5 | h5
  · exact Or.inr (Or.inl ⟨mul_pos_of_neg_of_neg h5 ha, mul_pos_of_neg_of_neg h5 hb⟩)
  · left; exact ⟨t + h.re, by simp [hΨ, h5]⟩
  · exact Or.inr (Or.inr ⟨mul_neg_of_pos_of_neg h5 ha, mul_neg_of_pos_of_neg h5 hb⟩)

/-- The conclusion about one end of a leaf. -/
private def ElmEnd (X : ℂ → ℂ) (z : ℂ) (σ : ℝ → ℂ) (l : Filter ℝ) (F : ℂ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ F z = 0 ∧ fderiv ℝ F z ≠ 0 ∧
    (∀ᶠ t in l, F (σ t) = 0 ∧ fderiv ℝ F (σ t) (Complex.I * X (σ t)) < 0 ∧
      ∀ᶠ p in 𝓝 (σ t), p ∈ range σ ∨ ElmStrong X F p) ∧
    ∀ᶠ p in 𝓝 z, p = z ∨ p ∈ range σ ∨ ¬ ElmBad X F p

private theorem elm_end' (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (z u : ℂ) (hu : ‖u‖ = 1) (hX0 : X z = 0) (ν : ℝ)
    (hν : ν ≠ 0) (hA1 : fderiv ℝ X z u = (ν : ℂ) * u)
    (hl : 0 < (conj u * fderiv ℝ X z (Complex.I * u)).im) (a : ℝ) (ha : a * ν < 0)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ ((a : ℂ) * X (σ t)) t) (hσ0 : Tendsto σ atTop (𝓝 z))
    (hne : ∀ t, σ t ≠ z)
    (hdir : ∀ δ > 0, ∀ᶠ t in atTop, |(conj u * (σ t - z)).im| ≤ δ * (conj u * (σ t - z)).re) :
    ∃ F : ℂ → ℝ, ElmEnd X z σ atTop F := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := elm_end X hX z u hu hX0 ν hν hA1 hl a ha σ hσ hσ0 hne hdir
  refine ⟨F, h1, h2, h3, ?_, ?_⟩
  · filter_upwards [h4, hσ0.eventually (eventually_eventually_nhds.2 h5)] with t ht ht'
    refine ⟨ht.1, ht.2.2, ?_⟩
    have hc : Continuous fun p : ℂ => (conj u * (p - z)).re :=
      Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const))
    filter_upwards [ht', isOpen_ne.mem_nhds (hne t), hc.continuousAt.eventually (lt_mem_nhds ht.2.1)] with p hp hpz hpr
    rcases hp with h | ⟨s, h⟩ | h | h
    · exact absurd h hpz
    · exact Or.inl ⟨s, h.symm⟩
    · exact Or.inr h.2
    · exact absurd hpr (not_lt.2 h.1)
  · filter_upwards [h5] with p hp
    rcases hp with h | ⟨s, h⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨s, h.symm⟩)
    · exact Or.inr (Or.inr (elmStrong_not_bad h.2))
    · exact Or.inr (Or.inr h.2)

private theorem elm_source_end (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z : ℂ) (hX0 : X z = 0) (c : ℝ) (hc : 0 < c)
    (hA : fderiv ℝ X z = c • ContinuousLinearMap.id ℝ ℂ)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσ0 : Tendsto σ atBot (𝓝 z))
    (hne : ∀ t, σ t ≠ z) : ∃ F : ℂ → ℝ, ElmEnd X z σ atBot F := by
  obtain ⟨u, hu, hdir⟩ := elm_node_dir X (hX.of_le elm_two_le) z hX0 c hc hA σ hσ hσ0 hne
  have hAw : ∀ w, fderiv ℝ X z w = (c : ℂ) * w := fun w => by rw [hA]; simp
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := elm_end' X (hX.of_le (by simp)) z u hu hX0 c hc.ne' (hAw u)
    (by
      rw [hAw, show conj u * ((c : ℂ) * (Complex.I * u)) = (c : ℂ) * Complex.I by
        linear_combination ((c : ℂ) * Complex.I) * elm_conj_mul hu]
      simpa using hc) (-1) (by linarith) (fun t => σ (-t))
    (fun t => by
      have := (hσ (-t)).scomp t (hasDerivAt_neg t)
      exact this.congr_deriv (by simp)) (hσ0.comp tendsto_neg_atTop_atBot) (fun t => hne _)
    (fun δ hδ => tendsto_neg_atTop_atBot.eventually (hdir δ hδ))
  have hrange : range (fun t => σ (-t)) = range σ := by
    ext p; constructor
    · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨-t, by simp⟩
  rw [hrange] at h4 h5
  refine ⟨F, h1, h2, h3, ?_, h5⟩
  have := tendsto_neg_atBot_atTop.eventually h4
  simpa using this

private theorem elm_saddle_end (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z : ℂ) (hX0 : X z = 0)
    (hdet : (fderiv ℝ X z 1).re * (fderiv ℝ X z Complex.I).im -
      (fderiv ℝ X z 1).im * (fderiv ℝ X z Complex.I).re < 0)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσ0 : Tendsto σ atTop (𝓝 z))
    (hne : ∀ t, σ t ≠ z) : ∃ F : ℂ → ℝ, ElmEnd X z σ atTop F := by
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  obtain ⟨u, ν, hu, hν, hAu, hl⟩ := elm_saddle_dir (fderiv ℝ X z) hdet
  have huu := elm_conj_mul hu
  have hu0 : conj u ≠ 0 := fun h => by simp [h] at huu
  have hcone := elm_cone_normal (fun w => conj u * X (z + u * w))
    (contDiff_const.mul (hX1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))) (by simp [hX0]) ν hν
  have hYd : ∀ w, fderiv ℝ (fun w => conj u * X (z + u * w)) 0 w = conj u * fderiv ℝ X z (u * w) := by
    intro w
    have h0 : HasFDerivAt (fun w : ℂ => z + u * w) (ContinuousLinearMap.mul ℝ ℂ u) 0 :=
      ((ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt).const_add z
    have h1 : HasFDerivAt X (fderiv ℝ X z) (z + u * 0) := by
      rw [mul_zero, add_zero]; exact (hX1.differentiable one_ne_zero z).hasFDerivAt
    have h2 := (ContinuousLinearMap.mul ℝ ℂ (conj u)).hasFDerivAt.comp (0 : ℂ) (h1.comp (0 : ℂ) h0)
    have h3 : fderiv ℝ (fun w => conj u * X (z + u * w)) 0 = _ := h2.fderiv
    rw [h3]; simp
  have hdir := hcone (by rw [hYd, mul_one, hAu]; linear_combination (ν : ℂ) * huu)
    (by rw [hYd, mul_comm u]; exact hl) (fun t => conj u * (σ t - z))
    (fun t => by
      have h1 := ((hσ t).sub_const z).const_mul (conj u)
      have e : z + u * (conj u * (σ t - z)) = σ t := by linear_combination (σ t - z) * huu
      change HasDerivAt _ (conj u * X (z + u * (conj u * (σ t - z)))) t
      rw [e]; exact h1)
    (by simpa using (hσ0.sub_const z).const_mul (conj u))
    (fun t => mul_ne_zero hu0 (sub_ne_zero.2 (hne t)))
  have hσ1 : ∀ t, HasDerivAt σ (((1 : ℝ) : ℂ) * X (σ t)) t := fun t => by simpa using hσ t
  rcases hdir with h | h
  · exact elm_end' X hX1 z u hu hX0 ν hν.ne hAu hl 1 (by linarith) σ hσ1 hσ0 hne h
  · refine elm_end' X hX1 z (-u) (by rwa [norm_neg]) hX0 ν hν.ne (by rw [map_neg, hAu]; ring)
      (by
        have : conj (-u) * fderiv ℝ X z (Complex.I * -u) = conj u * fderiv ℝ X z (Complex.I * u) := by
          rw [mul_neg, map_neg, map_neg, neg_mul_neg]
        rw [this]; exact hl) 1 (by linarith) σ hσ1 hσ0 hne fun δ hδ => ?_
    filter_upwards [h δ hδ] with t ht
    have e : conj (-u) * (σ t - z) = -(conj u * (σ t - z)) := by rw [map_neg]; ring
    rw [e, Complex.neg_im, Complex.neg_re, abs_neg]; exact ht

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff ComplexConjugate

section pull
variable {X φ : ℂ → ℂ} {F : ℂ → ℝ}

private theorem elm_pull_fderiv (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ 1 F) (p w : ℂ) :
    fderiv ℝ (fun p => F (φ p)) p w = fderiv ℝ F (φ p) (fderiv ℝ φ p w) := by
  have h : HasFDerivAt (fun p => F (φ p)) ((fderiv ℝ F (φ p)).comp (fderiv ℝ φ p)) p :=
    (hF.differentiable one_ne_zero (φ p)).hasFDerivAt.comp p (hφ.differentiable (by simp) p).hasFDerivAt
  rw [h.fderiv]; rfl

private theorem elm_pull_strong (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ 1 F)
    (hinv : ∀ p, fderiv ℝ φ p (X p) = X (φ p)) {p : ℂ} (h : ElmStrong X F (φ p)) :
    ElmStrong X (fun p => F (φ p)) p := by
  unfold ElmStrong at h ⊢
  rw [elm_pull_fderiv hφ hF, hinv]; exact h

private theorem elm_surj (A : ℂ →L[ℝ] ℂ) (hA : 0 < elmW (A 1) (A Complex.I)) : Function.Surjective A := by
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine elmW_zero_right fun w => ?_
    have h1 := elmW_map A a w
    rw [ha] at h1
    have h2 : elmW 0 (A w) = 0 := by simp [elmW]
    rw [h2, eq_comm] at h1
    exact (mul_eq_zero.1 h1).resolve_left hA.ne'
  exact LinearMap.surjective_of_injective (f := (A : ℂ →ₗ[ℝ] ℂ)) hinj

private theorem elm_pull_bad (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ 1 F)
    (hinv : ∀ p, fderiv ℝ φ p (X p) = X (φ p)) {p : ℂ}
    (hJ : 0 < elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I))
    (h : ElmBad X (fun p => F (φ p)) p) : ElmBad X F (φ p) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I) * c, by positivity, fun w => ?_⟩
  obtain ⟨v, rfl⟩ := elm_surj _ hJ w
  rw [← hinv, elmW_map, h v, elm_pull_fderiv hφ hF]
  ring

private theorem elm_pull_neg (hφ : ContDiff ℝ ∞ φ) (hF : ContDiff ℝ 1 F)
    (hinv : ∀ p, fderiv ℝ φ p (X p) = X (φ p)) {p : ℂ}
    (hJ : 0 < elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I)) (hX : X p ≠ 0)
    (h0 : fderiv ℝ F (φ p) (X (φ p)) = 0) (h1 : fderiv ℝ F (φ p) (Complex.I * X (φ p)) < 0) :
    fderiv ℝ (fun p => F (φ p)) p (Complex.I * X p) < 0 := by
  rw [elm_pull_fderiv hφ hF]
  set P := fderiv ℝ φ p with hP
  set Y := X (φ p) with hY
  have hn : 0 < Complex.normSq (X p) := Complex.normSq_pos.2 hX
  have hYn : 0 < Complex.normSq Y := by
    refine Complex.normSq_pos.2 fun h => ?_
    rw [h] at h1; simp at h1
  have e1 : elmW Y (P (Complex.I * X p)) = elmW (P 1) (P Complex.I) * Complex.normSq (X p) := by
    rw [hY, ← hinv, elmW_map]
    congr 1
    simp [elmW, Complex.normSq_apply]
  set v := P (Complex.I * X p) with hv
  -- `|Y|² v = ⟨Y, v⟩ Y + ω(Y, v) i Y`
  have e2 : Complex.normSq Y • v = (Y.re * v.re + Y.im * v.im) • Y + elmW Y v • (Complex.I * Y) := by
    apply Complex.ext
    · simp [elmW, Complex.normSq_apply]; ring
    · simp [elmW, Complex.normSq_apply]; ring
  have e3 := congrArg (fderiv ℝ F (φ p)) e2
  rw [map_smul, map_add, map_smul, map_smul, h0, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, e1] at e3
  have e4 : elmW (P 1) (P Complex.I) * Complex.normSq (X p) * fderiv ℝ F (φ p) (Complex.I * Y) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hJ hn) h1
  rw [← e3] at e4
  by_contra hcon
  exact absurd e4 (not_lt.2 (mul_nonneg hYn.le (not_lt.1 hcon)))

end pull

/-- The requirements on a defining function of `K` at a point of `K`. -/
private def ElmGood (X : ℂ → ℂ) (K : Set ℂ) (F : ℂ → ℝ) (k : ℂ) : Prop :=
  F k = 0 ∧ fderiv ℝ F k ≠ 0 ∧ ∀ᶠ p in 𝓝 k, p ∉ K → ¬ ElmBad X F p

private theorem ElmGood.congr {X : ℂ → ℂ} {K : Set ℂ} {F G : ℂ → ℝ} {k : ℂ} (h : ElmGood X K G k)
    (e : F =ᶠ[𝓝 k] G) : ElmGood X K F k := by
  refine ⟨e.eq_of_nhds.trans h.1, by rw [e.fderiv_eq]; exact h.2.1, ?_⟩
  filter_upwards [h.2.2, e.eventuallyEq_nhds] with p hp he hpK hb
  refine hp hpK ?_
  unfold ElmBad at hb ⊢
  rwa [he.fderiv_eq] at hb

private theorem ElmGood.smul {X : ℂ → ℂ} {K : Set ℂ} {F : ℂ → ℝ} {k : ℂ} (hF : ContDiff ℝ 1 F)
    (h : ElmGood X K F k) {C : ℝ} (hC : 0 < C) : ElmGood X K (fun p => C * F p) k := by
  have hd : ∀ p, fderiv ℝ (fun p => C * F p) p = C • fderiv ℝ F p := fun p =>
    ((hF.differentiable one_ne_zero p).hasFDerivAt.const_mul C).fderiv
  refine ⟨by simp [h.1], by rw [hd]; exact smul_ne_zero hC.ne' h.2.1, ?_⟩
  filter_upwards [h.2.2] with p hp hpK hb
  obtain ⟨c, hc, hb⟩ := hb
  refine hp hpK ⟨c * C, by positivity, fun w => ?_⟩
  rw [hb w, hd]; simp; ring

/-- The gluing functions near a leaf from a source to a saddle. -/
private theorem elm_planar (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXs : HasCompactSupport X) (z₁ z₂ : ℂ)
    (h₁ : X z₁ = 0) (c : ℝ) (hc : 0 < c) (hA : fderiv ℝ X z₁ = c • ContinuousLinearMap.id ℝ ℂ)
    (h₂ : X z₂ = 0)
    (hdet : (fderiv ℝ X z₂ 1).re * (fderiv ℝ X z₂ Complex.I).im -
      (fderiv ℝ X z₂ 1).im * (fderiv ℝ X z₂ Complex.I).re < 0) (htr : 0 < elmDiv X z₂)
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσb : Tendsto σ atBot (𝓝 z₁))
    (hσt : Tendsto σ atTop (𝓝 z₂)) :
    (∀ t, X (σ t) ≠ 0) ∧ ∃ (W F : ℂ → ℝ), ContDiff ℝ ∞ W ∧ (∀ p, 0 < W p) ∧ ContDiff ℝ 1 F ∧
      ∀ k ∈ insert z₁ (insert z₂ (range σ)), 0 < elmDiv (fun p => W p • X p) k ∧
        ElmGood X (insert z₁ (insert z₂ (range σ))) F k := by
  set K := insert z₁ (insert z₂ (range σ)) with hK
  have hrK : ∀ {p}, p ∈ range σ → p ∈ K := fun h => Or.inr (Or.inr h)
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  -- the flow
  obtain ⟨Φ, hΦ, hΦ0, hΦa, hΦd, hΦi, hΦX⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hX
    ⟨tsupport X, hXs, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
  obtain ⟨L, hL⟩ := hX1.lipschitzWith_of_hasCompactSupport hXs one_ne_zero
  have hflow : ∀ γ : ℝ → ℂ, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ s t, Φ t (γ s) = γ (t + s) := by
    intro γ hγ s t
    have := ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := L) (t₀ := 0)
      (f := fun t => Φ t (γ s)) (g := fun t => γ (t + s)) (fun _ => hL.lipschitzOnWith)
      (fun t => ⟨hΦd t _, mem_univ _⟩) (fun t => ⟨(hγ (t + s)).comp_add_const t s, mem_univ _⟩)
      (by simp [hΦ0])
    exact congrFun this t
  have hfix : ∀ z, X z = 0 → ∀ t, Φ t z = z := fun z hz t =>
    hflow (fun _ => z) (fun t => by rw [hz]; exact hasDerivAt_const _ _) 0 t
  have hz12 : z₁ ≠ z₂ := by
    rintro rfl
    rw [hA] at hdet
    simp at hdet
    nlinarith
  have hne : ∀ z, X z = 0 → ∀ t, σ t ≠ z := by
    intro z hz t ht
    have hcst : ∀ s, σ s = z := fun s => by
      have := hflow σ hσ t (s - t)
      rw [ht, hfix z hz, sub_add_cancel] at this
      exact this.symm
    have hcst' : σ = fun _ => z := funext hcst
    have e1 : z₁ = z := tendsto_nhds_unique hσb (by rw [hcst']; exact tendsto_const_nhds)
    have e2 : z₂ = z := tendsto_nhds_unique hσt (by rw [hcst']; exact tendsto_const_nhds)
    exact hz12 (e1.trans e2.symm)
  have hXσ : ∀ t, X (σ t) ≠ 0 := fun t h => hne _ h t rfl
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  -- the two ends
  obtain ⟨F₁, hF₁, hF₁0, hF₁d, hF₁σ, hF₁n⟩ := elm_source_end X hX z₁ h₁ c hc hA σ hσ hσb (hne _ h₁)
  obtain ⟨F₂, hF₂, hF₂0, hF₂d, hF₂σ, hF₂n⟩ := elm_saddle_end X hX z₂ h₂ hdet σ hσ hσt (hne _ h₂)
  have hDc : Continuous (elmDiv X) := by
    have := hX1.continuous_fderiv one_ne_zero
    exact (Complex.continuous_re.comp (this.clm_apply continuous_const)).add
      (Complex.continuous_im.comp (this.clm_apply continuous_const))
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 hF₁σ
  obtain ⟨T₂', hT₂'⟩ := eventually_atTop.1 (hF₂σ.and (hσt.eventually (hDc.continuousAt.eventually (lt_mem_nhds htr))))
  -- a ball about the source
  set N : ℂ → ℝ := fun p => Complex.normSq (p - z₁) with hN
  have hNn : ∀ p, N p = ‖p - z₁‖ ^ 2 := fun p => Complex.normSq_eq_norm_sq _
  set I : ℂ → ℝ := fun p => (p - z₁).re * (X p).re + (p - z₁).im * (X p).im with hI
  obtain ⟨r, hr, hrb⟩ : ∃ r > 0, ∀ p ∈ ball z₁ r, 0 ≤ I p ∧ 0 < elmDiv X p := by
    have hd1 : 0 < elmDiv X z₁ := by
      simp only [elmDiv, hA]; simp; linarith
    have h := (hX1.differentiable one_ne_zero z₁).hasFDerivAt
    have h2 := (hasFDerivAt_iff_isLittleO.1 h).def hc
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (hDc.continuousAt.eventually (lt_mem_nhds hd1)))
    refine ⟨r, hr, fun p hp => ⟨?_, (h3 p hp).2⟩⟩
    have h4 := (h3 p hp).1
    rw [h₁, sub_zero, hA] at h4
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul] at h4
    set w := p - z₁ with hw
    set R := X p - (c : ℂ) * w with hR
    have h5 : I p = c * ‖w‖ ^ 2 + (conj w * R).re := by
      have h50 : I p = w.re * (X p).re + w.im * (X p).im := rfl
      rw [h50, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hR]; ring
    have h6 := (abs_le.1 (Complex.abs_re_le_norm (conj w * R))).1
    rw [norm_mul, Complex.norm_conj] at h6
    have h7 := mul_le_mul_of_nonneg_left h4 (norm_nonneg w)
    rw [h5]; nlinarith
  obtain ⟨r₀, hr₀, hr₀r, hr₀σ, hr₀z⟩ : ∃ r₀ > 0, r₀ ≤ r ∧ (∀ t ≥ T₁, r₀ ≤ dist (σ t) z₁) ∧ r₀ ≤ dist z₂ z₁ := by
    have hd : 0 < dist z₂ z₁ := dist_pos.2 hz12.symm
    have h3 : ∀ᶠ t in atTop, dist z₂ z₁ / 2 < dist (σ t) z₁ :=
      (hσt.dist tendsto_const_nhds).eventually (lt_mem_nhds (by linarith))
    obtain ⟨T', hT'⟩ := eventually_atTop.1 h3
    obtain ⟨m, hm, hm'⟩ := (isCompact_Icc (a := T₁) (b := T')).exists_forall_le' (a := (0 : ℝ))
      (f := fun t => dist (σ t) z₁) (hσc.dist continuous_const).continuousOn
      fun t _ => dist_pos.2 (hne _ h₁ t)
    refine ⟨min r (min m (dist z₂ z₁ / 2)), by positivity, min_le_left _ _, fun t ht => ?_, ?_⟩
    · rcases le_total t T' with h | h
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hm' t ⟨ht, h⟩)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hT' t h).le
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  -- the cutoff
  set b : ℝ := 8 / r₀ ^ 2 with hb
  have hb0 : 0 < b := by positivity
  set χ : ℂ → ℝ := fun p => Real.smoothTransition (2 - b * N p) with hχ
  have hNs : ContDiff ℝ ∞ N := by
    have : N = fun p => (p - z₁).re * (p - z₁).re + (p - z₁).im * (p - z₁).im := by
      funext p; exact Complex.normSq_apply _
    rw [this]
    have a1 : ContDiff ℝ ∞ fun p : ℂ => (p - z₁).re := Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
    have a2 : ContDiff ℝ ∞ fun p : ℂ => (p - z₁).im := Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
    exact (a1.mul a1).add (a2.mul a2)
  have hNX : ∀ p, fderiv ℝ N p (X p) = 2 * I p := by
    intro p
    have a1 : HasFDerivAt (fun p : ℂ => (p - z₁).re) Complex.reCLM p :=
      Complex.reCLM.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const z₁)
    have a2 : HasFDerivAt (fun p : ℂ => (p - z₁).im) Complex.imCLM p :=
      Complex.imCLM.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const z₁)
    have a3 : HasFDerivAt N _ p := ((a1.mul a1).add (a2.mul a2))
    rw [a3.fderiv]; simp [hI]; ring
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hNs))
  have hχ0 : ∀ p, 0 ≤ χ p := fun p => Real.smoothTransition.nonneg _
  have hχ1 : ∀ p, χ p ≤ 1 := fun p => Real.smoothTransition.le_one _
  have hNc : Continuous N := hNs.continuous
  have hbN : Continuous fun p => b * N p := continuous_const.mul hNc
  have hfar : ∀ p, r₀ ≤ dist p z₁ → ∀ᶠ q in 𝓝 p, χ q = 0 := by
    intro p hp
    have h3 : 2 < b * N p := by
      rw [hNn, ← dist_eq_norm, hb, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      have : r₀ ^ 2 ≤ dist p z₁ ^ 2 := pow_le_pow_left₀ hr₀.le hp 2
      nlinarith [pow_pos hr₀ 2]
    filter_upwards [hbN.continuousAt.eventually (lt_mem_nhds h3)] with q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hnear : ∀ p, b * N p < 1 → ∀ᶠ q in 𝓝 p, χ q = 1 := by
    intro p hp
    filter_upwards [hbN.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hχd : ∀ p, fderiv ℝ χ p (X p) ≤ 0 ∧ (r₀ ≤ dist p z₁ → fderiv ℝ χ p (X p) = 0) := by
    intro p
    have h0 : r₀ ≤ dist p z₁ → fderiv ℝ χ p (X p) = 0 := fun h => by
      have : χ =ᶠ[𝓝 p] fun _ => 0 := hfar p h
      rw [this.fderiv_eq]; simp
    refine ⟨?_, h0⟩
    by_cases h : r₀ ≤ dist p z₁
    · exact (h0 h).le
    have hIp := (hrb p ((not_le.1 h).trans_le hr₀r)).1
    let f : ℂ → ℝ := fun p => 2 - b * N p
    have a1 : HasFDerivAt f (-(b • fderiv ℝ N p)) p :=
      ((hNs.differentiable (by simp) p).hasFDerivAt.const_mul b).const_sub 2
    have a2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (f p)) (f p) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have a3 : HasFDerivAt (Real.smoothTransition ∘ f)
        (deriv Real.smoothTransition (f p) • -(b • fderiv ℝ N p)) p := a2.comp_hasFDerivAt p a1
    change fderiv ℝ (Real.smoothTransition ∘ f) p (X p) ≤ 0
    rw [a3.fderiv]
    change deriv Real.smoothTransition (2 - b * N p) * -(b * fderiv ℝ N p (X p)) ≤ 0
    rw [hNX]
    have h4 : 0 ≤ deriv Real.smoothTransition (2 - b * N p) := Real.smoothTransition.monotone.deriv_nonneg
    have h5 : 0 ≤ b * (2 * I p) := by positivity
    nlinarith
  -- the times
  obtain ⟨t₀, ht₀T, ht₀⟩ : ∃ t₀ ≤ T₁, ∀ t ≤ t₀, b * N (σ t) < 1 := by
    have h3 : Tendsto (fun t => b * N (σ t)) atBot (𝓝 0) := by
      have h4 : Tendsto (fun t => b * N (σ t)) atBot (𝓝 (b * N z₁)) := (hbN.tendsto z₁).comp hσb
      have h5 : b * N z₁ = 0 := by simp [hN]
      rwa [h5] at h4
    obtain ⟨T', hT'⟩ := eventually_atBot.1 (h3.eventually (gt_mem_nhds one_pos))
    exact ⟨min T' T₁, min_le_right _ _, fun t ht => hT' t (ht.trans (min_le_left _ _))⟩
  set T₂ := T₂' + 1 with hT₂
  set τ := T₂ - t₀ with hτ
  set φ : ℂ → ℂ := Φ τ with hφ
  have hφs : ContDiff ℝ ∞ φ := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hφX : ∀ p, fderiv ℝ φ p (X p) = X (φ p) := hΦX τ
  have hφσ : ∀ t, φ (σ t) = σ (τ + t) := fun t => hflow σ hσ t τ
  have hφinv : ∀ p, Φ (-τ) (φ p) = p := fun p => by rw [hφ, hΦa, neg_add_cancel, hΦ0]
  have hφr : ∀ p, φ p ∈ range σ → p ∈ range σ := by
    rintro p ⟨s, hs⟩
    exact ⟨-τ + s, by rw [← hflow σ hσ s (-τ), hs, hφinv]⟩
  have hφz : φ z₂ = z₂ := hfix z₂ h₂ τ
  -- the Jacobian
  set J : ℂ → ℝ := fun p => elmW (fderiv ℝ φ p 1) (fderiv ℝ φ p Complex.I) with hJ
  have hJpos : ∀ p, 0 < J p := by
    intro p
    have hsp : ∀ s w, fderiv ℝ (Φ s) p w = fderiv ℝ (fun q : ℝ × ℂ => Φ q.1 q.2) (s, p) (0, w) := by
      intro s w
      have a1 : HasFDerivAt (fun q : ℂ => (s, q)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p := hasFDerivAt_prodMk_right s p
      have a2 := ((hΦ.differentiable (by simp) (s, p)).hasFDerivAt).comp p a1
      have a3 : fderiv ℝ (Φ s) p = _ := a2.fderiv
      rw [a3]; simp
    have hcont : ∀ w, Continuous fun s => fderiv ℝ (Φ s) p w := by
      intro w
      simp only [hsp]
      exact ((hΦ.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    set j : ℝ → ℝ := fun s => elmW (fderiv ℝ (Φ s) p 1) (fderiv ℝ (Φ s) p Complex.I) with hj
    have hjc : Continuous j :=
      ((Complex.continuous_re.comp (hcont 1)).mul (Complex.continuous_im.comp (hcont Complex.I))).sub
        ((Complex.continuous_im.comp (hcont 1)).mul (Complex.continuous_re.comp (hcont Complex.I)))
    have hj0 : j 0 = 1 := by
      have : Φ 0 = id := funext hΦ0
      simp [hj, this, elmW]
    have hjne : ∀ s, j s ≠ 0 := by
      intro s hs
      -- a kernel vector
      set A := fderiv ℝ (Φ s) p with hAdef
      have hk : ∀ w, A w = 0 → w = 0 := (injective_iff_map_eq_zero _).1 (hΦi s p)
      have hz : ∀ a b, elmW (A a) (A b) = 0 := fun a b => by
        rw [elmW_map]; exact mul_eq_zero_of_left hs _
      have hsur : Function.Surjective A := LinearMap.surjective_of_injective (f := (A : ℂ →ₗ[ℝ] ℂ)) (hΦi s p)
      have h1 : A 1 = 0 := elmW_zero_right fun w => by obtain ⟨v, rfl⟩ := hsur w; exact hz 1 v
      exact one_ne_zero (hk 1 h1)
    by_contra hcon
    have hmem : (0 : ℝ) ∈ uIcc (j 0) (j τ) := by
      rw [hj0, uIcc_comm]; exact Icc_subset_uIcc ⟨not_lt.1 hcon, zero_le_one⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hjc.continuousOn hmem
    exact hjne s hs
  have hJs : ContDiff ℝ ∞ J := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφs.fderiv_right (m := ∞) le_rfl
    have hv : ∀ w, ContDiff ℝ ∞ fun p => fderiv ℝ φ p w := fun w => hd.clm_apply contDiff_const
    exact ((Complex.reCLM.contDiff.comp (hv 1)).mul (Complex.imCLM.contDiff.comp (hv Complex.I))).sub
      ((Complex.imCLM.contDiff.comp (hv 1)).mul (Complex.reCLM.contDiff.comp (hv Complex.I)))
  -- the pulled back function
  set G : ℂ → ℝ := fun p => F₂ (φ p) with hG
  have hGs : ContDiff ℝ 1 G := hF₂.comp (hφs.of_le (by simp))
  have hGσ : ∀ t ≥ t₀, G (σ t) = 0 ∧ fderiv ℝ G (σ t) (Complex.I * X (σ t)) < 0 ∧
      ∀ᶠ p in 𝓝 (σ t), p ∈ range σ ∨ ElmStrong X G p := by
    intro t ht
    have h3 : T₂' < τ + t := by rw [hτ, hT₂]; linarith
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := hT₂' _ h3.le
    rw [← hφσ] at a1 a2 a3
    refine ⟨a1, ?_, ?_⟩
    · refine elm_pull_neg hφs hF₂ hφX (hJpos _) (hXσ t) ?_ a2
      have h4 : HasDerivAt (fun s => F₂ (σ s)) (fderiv ℝ F₂ (σ (τ + t)) (X (σ (τ + t)))) (τ + t) :=
        (hF₂.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ (hσ _)
      have h5 : (fun s => F₂ (σ s)) =ᶠ[𝓝 (τ + t)] fun _ => 0 := by
        filter_upwards [lt_mem_nhds h3] with s hs using (hT₂' s (le_of_lt hs)).1.1
      rw [hφσ]
      exact h4.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq h5)
    · filter_upwards [hφs.continuous.continuousAt.eventually a3] with p hp
      exact hp.imp (hφr p) (elm_pull_strong hφs hF₂ hφX)
  have hGz : ElmGood X K G z₂ := by
    refine ⟨by simp only [hG, hφz, hF₂0], fun h => hF₂d ?_, ?_⟩
    · ext w
      obtain ⟨v, rfl⟩ := elm_surj _ (hJpos z₂) w
      have := elm_pull_fderiv hφs hF₂ z₂ v
      rw [hφz] at this
      rw [← this]
      change fderiv ℝ G z₂ v = _
      rw [h]; simp
    · have := hφs.continuous.continuousAt (x := z₂)
      rw [ContinuousAt, hφz] at this
      filter_upwards [this.eventually hF₂n] with p hp hpK hb
      rcases hp with h | h | h
      · refine hpK (Or.inr (Or.inl ?_))
        rw [← hφinv p, h, hfix z₂ h₂]
      · exact hpK (hrK (hφr p h))
      · exact h (elm_pull_bad hφs hF₂ hφX (hJpos p) hb)
  -- the constants
  obtain ⟨C, hC, hCσ⟩ : ∃ C > 0, ∀ t ∈ Icc t₀ T₁,
      C * fderiv ℝ G (σ t) (Complex.I * X (σ t)) < fderiv ℝ F₁ (σ t) (Complex.I * X (σ t)) := by
    have hcts : ∀ f : ℂ → ℝ, ContDiff ℝ 1 f → Continuous fun t => fderiv ℝ f (σ t) (Complex.I * X (σ t)) := by
      intro f hf
      exact ((hf.continuous_fderiv one_ne_zero).comp hσc).clm_apply
        (continuous_const.mul (hX.continuous.comp hσc))
    obtain ⟨m, hm, hm'⟩ := (isCompact_Icc (a := t₀) (b := T₁)).exists_forall_le' (a := (0 : ℝ))
      (f := fun t => -fderiv ℝ G (σ t) (Complex.I * X (σ t))) (hcts G hGs).neg.continuousOn
      fun t ht => by linarith [(hGσ t ht.1).2.1]
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀) (b := T₁)).exists_bound_of_continuousOn (hcts F₁ hF₁).continuousOn
    refine ⟨(|B| + 1) / m, by positivity, fun t ht => ?_⟩
    have a1 := hm' t ht
    have a2 := (abs_le.1 ((Real.norm_eq_abs _ ▸ hB t ht).trans (le_abs_self B))).1
    have a3 : (|B| + 1) / m * m = |B| + 1 := div_mul_cancel₀ _ hm.ne'
    have a4 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ (|B| + 1) / m by positivity)
    linarith
  obtain ⟨C', hC', hC'J⟩ : ∃ C' > 0, ∀ p ∈ closedBall z₁ r₀, 1 ≤ C' * J p := by
    obtain ⟨m, hm, hm'⟩ := (isCompact_closedBall z₁ r₀).exists_forall_le' (a := (0 : ℝ))
      hJs.continuous.continuousOn fun p _ => hJpos p
    refine ⟨1 / m, by positivity, fun p hp => ?_⟩
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm, one_mul]; exact hm' p hp
  set W : ℂ → ℝ := fun p => χ p + (1 - χ p) * (C' * J p) with hW
  set F : ℂ → ℝ := fun p => χ p * F₁ p + (1 - χ p) * (C * G p) with hF
  have hWs : ContDiff ℝ ∞ W := hχs.add ((contDiff_const.sub hχs).mul (contDiff_const.mul hJs))
  have hχ1s : ContDiff ℝ 1 χ := hχs.of_le (by simp)
  have hFs : ContDiff ℝ 1 F := (hχ1s.mul hF₁).add ((contDiff_const.sub hχ1s).mul (contDiff_const.mul hGs))
  have hχd' : ∀ p, HasFDerivAt χ (fderiv ℝ χ p) p := fun p => (hχs.differentiable (by simp) p).hasFDerivAt
  have hdW : ∀ p, fderiv ℝ W p (X p) = fderiv ℝ χ p (X p) * (1 - C' * J p) +
      (1 - χ p) * (C' * fderiv ℝ J p (X p)) := by
    intro p
    have a1 := (hχd' p).add (((hχd' p).const_sub 1).mul
      ((hJs.differentiable (by simp) p).hasFDerivAt.const_mul C'))
    have a2 : fderiv ℝ W p = _ := a1.fderiv
    rw [a2]; simp; ring
  have hdF : ∀ p w, fderiv ℝ F p w = χ p * fderiv ℝ F₁ p w + (1 - χ p) * (C * fderiv ℝ G p w) -
      fderiv ℝ χ p w * (C * G p - F₁ p) := by
    intro p w
    have a1 := ((hχd' p).mul (hF₁.differentiable one_ne_zero p).hasFDerivAt).add
      (((hχd' p).const_sub 1).mul ((hGs.differentiable one_ne_zero p).hasFDerivAt.const_mul C))
    have a2 : fderiv ℝ F p = _ := a1.fderiv
    rw [a2]; simp; ring
  refine ⟨hXσ, W, F, hWs, fun p => ?_, hFs, fun k hk => ⟨?_, ?_⟩⟩
  · have a1 : 0 < C' * J p := mul_pos hC' (hJpos p)
    rcases (hχ0 p).eq_or_lt with h | h
    · simp only [hW, ← h]; linarith
    · have : 0 ≤ (1 - χ p) * (C' * J p) := mul_nonneg (by linarith [hχ1 p]) a1.le
      simp only [hW]; linarith
  · -- the divergence
    have hdiv : elmDiv (fun p => W p • X p) k = W k * elmDiv X k + fderiv ℝ W k (X k) := by
      have a1 : HasFDerivAt (fun p => W p • X p) (W k • fderiv ℝ X k + (fderiv ℝ W k).smulRight (X k)) k :=
        (hWs.differentiable (by simp) k).hasFDerivAt.smul (hX.differentiable (by simp) k).hasFDerivAt
      simp only [elmDiv]
      rw [a1.fderiv]
      have a2 : fderiv ℝ W k (X k) = (X k).re * fderiv ℝ W k 1 + (X k).im * fderiv ℝ W k Complex.I := by
        conv_lhs => rw [elm_decomp (X k), map_add, map_smul, map_smul]
        rfl
      rw [a2]; simp; ring
    have hfl := elm_div_flow X φ hX hφs hφX k
    have e : elmDiv (fun p => W p • X p) k = χ k * elmDiv X k + (1 - χ k) * (C' * (J k * elmDiv X (φ k))) +
        fderiv ℝ χ k (X k) * (1 - C' * J k) := by
      rw [hdiv, hdW]
      simp only [hW]
      linear_combination ((1 - χ k) * C') * hfl
    have b1 : 0 ≤ fderiv ℝ χ k (X k) * (1 - C' * J k) := by
      by_cases h : r₀ ≤ dist k z₁
      · rw [(hχd k).2 h, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (hχd k).1
          (by linarith [hC'J k (mem_closedBall.2 (not_le.1 h).le)])
    have b2 : 0 < χ k → 0 < elmDiv X k := by
      intro h
      refine (hrb k ?_).2
      by_contra hcon
      have := (hfar k (hr₀r.trans (not_lt.1 hcon))).self_of_nhds
      linarith
    have b3 : χ k < 1 → 0 < elmDiv X (φ k) := by
      intro h
      rcases hk with rfl | rfl | ⟨t, rfl⟩
      · have := (hnear k (by simp [hN])).self_of_nhds
        linarith
      · rw [hφz]; exact htr
      · have ht : t₀ ≤ t := by
          by_contra hcon
          have := (hnear (σ t) (ht₀ t (not_le.1 hcon).le)).self_of_nhds
          linarith
        rw [hφσ]
        exact (hT₂' _ (by rw [hτ, hT₂]; linarith)).2
    have hC'Jk : 0 < C' * J k := mul_pos hC' (hJpos k)
    rw [e]
    rcases (hχ0 k).eq_or_lt with h | h
    · have := b3 (by linarith)
      have h5 := mul_pos hC'Jk this
      rw [← h]
      nlinarith
    · have h5 := mul_pos h (b2 h)
      rcases (hχ1 k).eq_or_lt with h6 | h6
      · rw [h6] at h5 ⊢; linarith
      · have h7 := mul_pos (show 0 < 1 - χ k by linarith) (mul_pos hC'Jk (b3 h6))
        nlinarith
  · -- the defining function
    have hF1 : ∀ p, (∀ᶠ q in 𝓝 p, χ q = 1) → F =ᶠ[𝓝 p] F₁ := fun p hp => by
      filter_upwards [hp] with q hq
      simp [hF, hq]
    have hF0 : ∀ p, (∀ᶠ q in 𝓝 p, χ q = 0) → F =ᶠ[𝓝 p] fun q => C * G q := fun p hp => by
      filter_upwards [hp] with q hq
      simp [hF, hq]
    have hreg : ∀ (f : ℂ → ℝ) (t : ℝ), (f (σ t) = 0 ∧ fderiv ℝ f (σ t) (Complex.I * X (σ t)) < 0 ∧
        ∀ᶠ p in 𝓝 (σ t), p ∈ range σ ∨ ElmStrong X f p) → ElmGood X K f (σ t) := by
      rintro f t ⟨a1, a2, a3⟩
      refine ⟨a1, fun h => ?_, ?_⟩
      · rw [h] at a2; simp at a2
      · filter_upwards [a3] with p hp hpK
        rcases hp with h | h
        · exact absurd (hrK h) hpK
        · exact elmStrong_not_bad h
    rcases hk with rfl | rfl | ⟨t, rfl⟩
    · refine ElmGood.congr ⟨hF₁0, hF₁d, ?_⟩ (hF1 k (hnear k (by simp [hN])))
      filter_upwards [hF₁n] with p hp hpK
      rcases hp with h | h | h
      · exact absurd (Or.inl h) hpK
      · exact absurd (hrK h) hpK
      · exact h
    · exact (hGz.smul hGs hC).congr (hF0 k (hfar k hr₀z))
    · by_cases ht1 : t ≤ t₀
      · exact (hreg F₁ t (hT₁ t (ht1.trans ht₀T))).congr (hF1 _ (hnear _ (ht₀ t ht1)))
      push_neg at ht1
      by_cases ht2 : T₁ ≤ t
      · exact ((hreg G t (hGσ t ht1.le)).smul hGs hC).congr (hF0 _ (hfar _ (hr₀σ t ht2)))
      push_neg at ht2
      -- the gluing region
      obtain ⟨a1, a2, a3⟩ := hT₁ t ht2.le
      obtain ⟨b1, b2, b3⟩ := hGσ t ht1.le
      have hCt := hCσ t ⟨ht1.le, ht2.le⟩
      set G₂ : ℂ → ℝ := fun p => C * G p - F₁ p with hG₂
      have hG₂s : ContDiff ℝ 1 G₂ := (contDiff_const.mul hGs).sub hF₁
      have hG₂d : ∀ p w, fderiv ℝ G₂ p w = C * fderiv ℝ G p w - fderiv ℝ F₁ p w := by
        intro p w
        have c1 := ((hGs.differentiable one_ne_zero p).hasFDerivAt.const_mul C).sub
          (hF₁.differentiable one_ne_zero p).hasFDerivAt
        have c2 : fderiv ℝ G₂ p = _ := c1.fderiv
        rw [c2]; simp
      have hside := elm_side σ (fun t => X (σ t)) hσ (hX.continuous.comp hσc) t (hXσ t) F₁ G₂ hF₁ hG₂s
        (by filter_upwards [gt_mem_nhds ht2] with s hs using (hT₁ s (le_of_lt hs)).1)
        (by
          filter_upwards [gt_mem_nhds ht2, lt_mem_nhds ht1] with s hs hs'
          simp only [hG₂]
          rw [(hT₁ s (le_of_lt hs)).1, (hGσ s (le_of_lt hs')).1]; simp)
        a2 (by rw [hG₂d]; linarith)
      refine hreg F t ⟨by simp [hF, a1, b1], ?_, ?_⟩
      · rw [hdF, a1, b1]
        have c1 : C * fderiv ℝ G (σ t) (Complex.I * X (σ t)) < 0 := mul_neg_of_pos_of_neg hC b2
        rcases (hχ0 (σ t)).eq_or_lt with h | h
        · rw [← h]; linarith
        · have c2 := mul_neg_of_pos_of_neg h a2
          have c3 : (1 - χ (σ t)) * (C * fderiv ℝ G (σ t) (Complex.I * X (σ t))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [hχ1 (σ t)]) c1.le
          linarith
      · filter_upwards [hside, a3, b3] with p c1 c2 c3
        rcases c1 with h | h | h
        · exact Or.inl h
        · -- the positive side
          rcases c2 with c2 | c2
          · exact Or.inl c2
          rcases c3 with c3 | c3
          · exact Or.inl c3
          refine Or.inr (Or.inl ?_)
          have hGp : 0 < G p := by
            have : 0 < C * G p := by have := h.2; simp only [hG₂] at this; linarith [h.1]
            exact (mul_pos_iff_of_pos_left hC).1 this
          have d1 : 0 < fderiv ℝ F₁ p (X p) := by
            rcases c2 with c | c
            · exact c.2
            · linarith [c.1, h.1]
          have d2 : 0 < C * fderiv ℝ G p (X p) := by
            rcases c3 with c | c
            · exact mul_pos hC c.2
            · linarith [c.1]
          have d3 : 0 < C * G p := mul_pos hC hGp
          have d4 : fderiv ℝ χ p (X p) * (C * G p - F₁ p) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (hχd p).1 h.2.le
          have e1 : 0 ≤ 1 - χ p := by linarith [hχ1 p]
          constructor
          · simp only [hF]
            rcases (hχ0 p).eq_or_lt with g | g
            · rw [← g]; linarith
            · have := mul_pos g h.1
              have := mul_nonneg e1 d3.le
              linarith
          · rw [hdF]
            rcases (hχ0 p).eq_or_lt with g | g
            · rw [← g]; linarith
            · have := mul_pos g d1
              have := mul_nonneg e1 d2.le
              linarith
        · -- the negative side
          rcases c2 with c2 | c2
          · exact Or.inl c2
          rcases c3 with c3 | c3
          · exact Or.inl c3
          refine Or.inr (Or.inr ?_)
          have hGp : G p < 0 := by
            have : C * G p < 0 := by have := h.2; simp only [hG₂] at this; linarith [h.1]
            by_contra hcon
            exact absurd this (not_lt.2 (mul_nonneg hC.le (not_lt.1 hcon)))
          have d1 : fderiv ℝ F₁ p (X p) < 0 := by
            rcases c2 with c | c
            · linarith [c.1, h.1]
            · exact c.2
          have d2 : C * fderiv ℝ G p (X p) < 0 := by
            rcases c3 with c | c
            · linarith [c.1]
            · exact mul_neg_of_pos_of_neg hC c.2
          have d3 : C * G p < 0 := mul_neg_of_pos_of_neg hC hGp
          have d4 : 0 ≤ fderiv ℝ χ p (X p) * (C * G p - F₁ p) :=
            mul_nonneg_of_nonpos_of_nonpos (hχd p).1 h.2.le
          have e1 : 0 ≤ 1 - χ p := by linarith [hχ1 p]
          constructor
          · simp only [hF]
            rcases (hχ0 p).eq_or_lt with g | g
            · rw [← g]; linarith
            · have := mul_neg_of_pos_of_neg g h.1
              have := mul_nonpos_of_nonneg_of_nonpos e1 d3.le
              linarith
          · rw [hdF]
            rcases (hχ0 p).eq_or_lt with g | g
            · rw [← g]; linarith
            · have := mul_neg_of_pos_of_neg g d1
              have := mul_nonpos_of_nonneg_of_nonpos e1 d2.le
              linarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff ComplexConjugate

private theorem elm_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

private theorem elm_tr (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) = (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- A curve with limits at both ends, together with the limits, is compact. -/
private theorem elm_compact (σ : ℝ → ℂ) (hσ : Continuous σ) (z₁ z₂ : ℂ) (h₁ : Tendsto σ atBot (𝓝 z₁))
    (h₂ : Tendsto σ atTop (𝓝 z₂)) : IsCompact (insert z₁ (insert z₂ (range σ))) := by
  have a1 : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := 
    tendsto_norm_cocompact_atTop (E := ℝ)
  have b1 := (h₁.comp (tendsto_neg_atTop_atBot.comp a1)).isCompact_insert_range_of_cocompact
    (hσ.comp (continuous_neg.comp continuous_abs))
  have b2 := (h₂.comp a1).isCompact_insert_range_of_cocompact (hσ.comp continuous_abs)
  convert b1.union b2 using 1
  ext p
  constructor
  · rintro (h | h | ⟨t, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases le_total t 0 with h | h
      · exact Or.inl (Or.inr ⟨t, by simp [abs_of_nonpos h]⟩)
      · exact Or.inr (Or.inr ⟨t, by simp [abs_of_nonneg h]⟩)
  · rintro ((h | ⟨t, rfl⟩) | (h | ⟨t, rfl⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- `ω(a, ·)` as a linear form. -/
private noncomputable def elmL : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

private theorem elmL_apply (a w : ℂ) : elmL a w = elmW a w := by simp [elmL, elmW]

private theorem elmL_add_fderiv (a : ℂ) (h : ℂ → ℝ) (p : ℂ) :
    elmL a + fderiv ℝ h p = 0 ↔ a + (⟨dt h p, -ds h p⟩ : ℂ) = 0 := by
  constructor
  · intro h0
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h0
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h0
    simp only [ContinuousLinearMap.add_apply, elmL_apply, ContinuousLinearMap.zero_apply, elmW,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, sub_zero] at h1 h2
    apply Complex.ext
    · simpa [dt] using h2
    · simp only [Complex.add_im, Complex.zero_im, ds]; linarith
  · intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im, dt, ds] at h1 h2
    ext w
    have hw : fderiv ℝ h p w = w.re * fderiv ℝ h p 1 + w.im * fderiv ℝ h p Complex.I := by
      conv_lhs => rw [elm_decomp w, map_add, map_smul, map_smul]
      rfl
    simp only [ContinuousLinearMap.add_apply, elmL_apply, ContinuousLinearMap.zero_apply, elmW]
    rw [hw]
    linear_combination w.im * h1 - w.re * h2

private theorem elm_div_eq (Y : ℂ → ℂ) (p : ℂ) : elmDiv Y p = (fderiv ℝ Y p 1).re + (fderiv ℝ Y p Complex.I).im := rfl

private theorem exists_exact_change_cancel_zeros_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₁ z₂ : ℂ)
    (h₁ : X z₁ = 0) (c : ℝ) (hc : 0 < c) (hA : fderiv ℝ X z₁ = c • ContinuousLinearMap.id ℝ ℂ)
    (h₂ : X z₂ = 0) (hdet : LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ))
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσb : Tendsto σ atBot (𝓝 z₁))
    (hσt : Tendsto σ atTop (𝓝 z₂)) :
    ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ p, 0 < W p) ∧
      (∀ k ∈ insert z₁ (insert z₂ (range σ)), 0 < (fderiv ℝ (fun p => W p • X p) k 1).re +
        (fderiv ℝ (fun p => W p • X p) k Complex.I).im) ∧
      ∀ N : Set ℂ, IsOpen N → insert z₁ (insert z₂ (range σ)) ⊆ N → ∀ δ > 0,
        ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
          ∀ p, W p • X p + (⟨dt h p, -ds h p⟩ : ℂ) = 0 ↔ X p = 0 ∧ p ≠ z₁ ∧ p ≠ z₂ := by
  have hσc : Continuous σ := continuous_iff_continuousAt.2 fun t => (hσ t).continuousAt
  have hKc := elm_compact σ hσc z₁ z₂ hσb hσt
  set K := insert z₁ (insert z₂ (range σ)) with hK
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  let θ : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  set Y : ℂ → ℂ := fun p => θ p • X p with hY
  have hYs : ContDiff ℝ ∞ Y := (θ.contDiff (n := (⊤ : ℕ∞))).smul hX
  have hYc : HasCompactSupport Y := θ.hasCompactSupport.smul_right
  have hYX : ∀ k ∈ K, Y =ᶠ[𝓝 k] X := by
    intro k hk
    have : k ∈ ball (0 : ℂ) (|R| + 1) := by
      have := hR hk
      rw [mem_closedBall] at this; rw [mem_ball]; linarith [le_abs_self R]
    filter_upwards [isOpen_ball.mem_nhds this] with p hp
    have : θ p = 1 := θ.one_of_mem_closedBall (ball_subset_closedBall hp)
    simp [hY, this]
  have k1 : z₁ ∈ K := Or.inl rfl
  have k2 : z₂ ∈ K := Or.inr (Or.inl rfl)
  have k3 : ∀ t, σ t ∈ K := fun t => Or.inr (Or.inr ⟨t, rfl⟩)
  rw [elm_det] at hdet
  rw [elm_tr] at htr
  obtain ⟨hne, W, F, hW, hW0, hF, hWF⟩ := elm_planar Y hYs hYc z₁ z₂ (by rw [(hYX _ k1).eq_of_nhds, h₁]) c hc
    (by rw [(hYX _ k1).fderiv_eq, hA]) (by rw [(hYX _ k2).eq_of_nhds, h₂]) (by rw [(hYX _ k2).fderiv_eq]; exact hdet)
    (by rw [elmDiv, (hYX _ k2).fderiv_eq]; exact htr) σ
    (fun t => by rw [(hYX _ (k3 t)).eq_of_nhds]; exact hσ t) hσb hσt
  refine ⟨W, hW, hW0, fun k hk => ?_, fun N hN hKN δ hδ => ?_⟩
  · have h1 := (hWF k hk).1
    have h2 : (fun p => W p • Y p) =ᶠ[𝓝 k] fun p => W p • X p := by
      filter_upwards [hYX k hk] with p hp; rw [hp]
    rwa [elmDiv, h2.fderiv_eq] at h1
  set M : Set ℂ := interior {p | p ∉ K → X p ≠ 0} ∩ N with hM
  have hKM : K ⊆ M := by
    intro k hk
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, hKN hk⟩
    filter_upwards [(hWF k hk).2.2.2, hYX k hk] with p hp hpY hpK h0
    exact hp hpK ⟨0, le_rfl, fun w => by rw [hpY, h0]; simp [elmW]⟩
  have hMX : ∀ p ∈ M, p ∉ K → X p ≠ 0 := fun p hp => interior_subset (s := {p | p ∉ K → X p ≠ 0}) hp.1
  obtain ⟨h, hh, hhc, hhs, hhδ, hh0⟩ := exists_add_fderiv_ne_zero_of_isCompact
    (fun p => elmL (W p • X p)) (elmL.continuous.comp (hW.continuous.smul hX.continuous)) F hF K M hKc
    (isOpen_interior.inter hN) hKM (fun k hk => (hWF k hk).2.1) (fun k hk => (hWF k hk).2.2.1)
    (fun p hp hpK h0 => by
      have h1 : W p • X p = 0 := elmW_zero_right fun w => by rw [← elmL_apply, h0]; rfl
      exact hMX p hp hpK ((smul_eq_zero.1 h1).resolve_left (hW0 p).ne'))
    (fun k hk => by
      filter_upwards [(hWF k hk).2.2.2, hYX k hk] with p hp hpY hpK c hc h0
      refine hp hpK ⟨c / W p, div_nonneg hc (hW0 p).le, fun w => ?_⟩
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h0
      simp only [ContinuousLinearMap.add_apply, elmL_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.zero_apply, smul_eq_mul] at h1
      have h2 : elmW (W p • X p) w = W p * elmW (X p) w := by simp [elmW]; ring
      rw [h2] at h1
      rw [hpY]
      have h3 := (hW0 p).ne'
      field_simp
      linarith) δ hδ
  refine ⟨h, hh, hhc, hhs.trans inter_subset_right, hhδ, fun p => ?_⟩
  by_cases hp : p ∈ M
  · refine iff_of_false (fun h0 => hh0 p hp ((elmL_add_fderiv _ _ _).2 h0)) ?_
    rintro ⟨a, b, d⟩
    by_cases hpK : p ∈ K
    · rcases hpK with e | e | ⟨t, rfl⟩
      · exact b e
      · exact d e
      · exact hne t (by rw [(hYX _ (k3 t)).eq_of_nhds, a])
    · exact hMX p hp hpK a
  · have h0 : fderiv ℝ h p = 0 := by
      by_contra hcon
      exact hp (hhs (support_fderiv_subset ℝ hcon))
    have h1 : (⟨dt h p, -ds h p⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [dt, ds, h0]
    rw [h1, add_zero, smul_eq_zero, or_iff_right (hW0 p).ne']
    exact ⟨fun h => ⟨h, fun e => hp (e ▸ hKM k1), fun e => hp (e ▸ hKM k2)⟩, fun h => h.1⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₁ z₂ : ℂ)
    (h₁ : X z₁ = 0) (c : ℝ) (hc : 0 < c) (hA : fderiv ℝ X z₁ = c • ContinuousLinearMap.id ℝ ℂ)
    (h₂ : X z₂ = 0) (hdet : LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ))
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσb : Tendsto σ atBot (𝓝 z₁))
    (hσt : Tendsto σ atTop (𝓝 z₂)) :
    ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ p, 0 < W p) ∧
      (∀ k ∈ insert z₁ (insert z₂ (range σ)), 0 < (fderiv ℝ (fun p => W p • X p) k 1).re +
        (fderiv ℝ (fun p => W p • X p) k Complex.I).im) ∧
      ∀ N : Set ℂ, IsOpen N → insert z₁ (insert z₂ (range σ)) ⊆ N → ∀ δ > 0,
        ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
          ∀ p, W p • X p + (⟨dt h p, -ds h p⟩ : ℂ) = 0 ↔ X p = 0 ∧ p ≠ z₁ ∧ p ≠ z₂ :=
  exists_exact_change_cancel_zeros_aux X hX z₁ z₂ h₁ c hc hA h₂ hdet htr σ hσ hσb hσt

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Cancelling a source and a saddle joined by a leaf. Let `X` be a smooth vector field on `ℂ` with `X z₁ = X z₂ = 0`, where `DX(z₁)` is a
positive multiple of the identity, `det DX(z₂) < 0` and `tr DX(z₂) > 0`, and let `σ` be an integral curve of `X` from `z₁` at `-∞` to `z₂` at
`+∞`. Put `K = {z₁, z₂} ∪ σ(ℝ)`. There is a smooth `W > 0` such that `W • X` has positive divergence on `K` and, for every open `N ⊇ K` and
`δ > 0`, there is a smooth `h` with compact support in `N` and `|h| < δ` for which the zeros of `W • X + (∂ₜh, -∂ₛh)` are exactly the zeros
of `X` other than `z₁` and `z₂`. -/
theorem exists_exact_change_cancel_zeros (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₁ z₂ : ℂ)
    (h₁ : X z₁ = 0) (c : ℝ) (hc : 0 < c) (hA : fderiv ℝ X z₁ = c • ContinuousLinearMap.id ℝ ℂ)
    (h₂ : X z₂ = 0) (hdet : LinearMap.det (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ) < 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₂ : ℂ →ₗ[ℝ] ℂ))
    (σ : ℝ → ℂ) (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (hσb : Tendsto σ atBot (𝓝 z₁))
    (hσt : Tendsto σ atTop (𝓝 z₂)) :
    ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ p, 0 < W p) ∧
      (∀ k ∈ insert z₁ (insert z₂ (range σ)), 0 < (fderiv ℝ (fun p => W p • X p) k 1).re +
        (fderiv ℝ (fun p => W p • X p) k Complex.I).im) ∧
      ∀ N : Set ℂ, IsOpen N → insert z₁ (insert z₂ (range σ)) ⊆ N → ∀ δ > 0,
        ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ N ∧ (∀ p, |h p| < δ) ∧
          ∀ p, W p • X p + (⟨dt h p, -ds h p⟩ : ℂ) = 0 ↔ X p = 0 ∧ p ≠ z₁ ∧ p ≠ z₂ := by
  first
  | exact _root_.solution X hX z₁ z₂ h₁ c hc hA h₂ hdet htr σ hσ hσb hσt
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
