import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem nel_trace (A : ℂ →L[ℝ] ℂ) : LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re + (A Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem nel_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem nel_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = ⟨(A 1).re * w.re + (A Complex.I).re * w.im, (A 1).im * w.re + (A Complex.I).im * w.im⟩ := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp <;> ring

/-- derivative of a quadratic form in the coordinates of `z - z₀` -/
private theorem nel_quad (z₀ : ℂ) (a b c : ℝ) (z : ℂ) :
    HasFDerivAt (fun z : ℂ => a * (z - z₀).re ^ 2 + 2 * b * ((z - z₀).re * (z - z₀).im) +
        c * (z - z₀).im ^ 2)
      ((2 * (a * (z - z₀).re + b * (z - z₀).im)) • Complex.reCLM +
        (2 * (b * (z - z₀).re + c * (z - z₀).im)) • Complex.imCLM) z := by
  have h1 : HasFDerivAt (fun z : ℂ => (z - z₀).re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)
  have h2 : HasFDerivAt (fun z : ℂ => (z - z₀).im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)
  have h := (((h1.pow 2).const_mul a).add ((h1.mul h2).const_mul (2 * b))).add
    ((h2.pow 2).const_mul c)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun k => ?_)
  simp
  ring

private theorem nel_quad_contDiff (z₀ : ℂ) (a b c : ℝ) :
    ContDiff ℝ ∞ (fun z : ℂ => a * (z - z₀).re ^ 2 + 2 * b * ((z - z₀).re * (z - z₀).im) +
        c * (z - z₀).im ^ 2) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => (z - z₀).re) :=
    Complex.reCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => (z - z₀).im) :=
    Complex.imCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  fun_prop

private theorem nel_alg_low (p u v m s t : ℝ) :
    (p * v - m * u) * (s ^ 2 + t ^ 2) ≤ (p * v - m * u + v ^ 2 + u ^ 2) * s ^ 2 +
      2 * (-(v * m + p * u)) * (s * t) + (p * v - m * u + m ^ 2 + p ^ 2) * t ^ 2 := by
  nlinarith [sq_nonneg (v * s - m * t), sq_nonneg (p * t - u * s)]

private theorem nel_alg_lin (p u v m s t : ℝ) :
    2 * ((p * v - m * u + v ^ 2 + u ^ 2) * s + -(v * m + p * u) * t) * (p * s + m * t) +
      2 * (-(v * m + p * u) * s + (p * v - m * u + m ^ 2 + p ^ 2) * t) * (u * s + v * t) =
      2 * (p * v - m * u) * (p + v) * (s ^ 2 + t ^ 2) := by ring

private theorem nel_alg_rot (p u v m s t f c : ℝ) :
    2 * ((p * v - m * u + v ^ 2 + u ^ 2) * s + -(v * m + p * u) * t) *
        (f * ((v - p) / 2 * s - m * t) +
          c * (2 * (-(v * m + p * u) * s + (p * v - m * u + m ^ 2 + p ^ 2) * t))) +
      2 * (-(v * m + p * u) * s + (p * v - m * u + m ^ 2 + p ^ 2) * t) *
        -(f * (u * s + (v - p) / 2 * t) +
          c * (2 * ((p * v - m * u + v ^ 2 + u ^ 2) * s + -(v * m + p * u) * t))) =
      f * ((p + v) * ((p * v - m * u + v ^ 2 + u ^ 2) * s ^ 2 +
        2 * (-(v * m + p * u)) * (s * t) + (p * v - m * u + m ^ 2 + p ^ 2) * t ^ 2) -
        2 * (p * v - m * u) * (p + v) * (s ^ 2 + t ^ 2)) := by ring

private theorem exists_exact_change_fderiv_eq_smul_id_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ fderiv ℝ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ =
        (LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) / 2) • ContinuousLinearMap.id ℝ ℂ := by
  set B := fderiv ℝ X z₀ with hB
  have hBw := nel_apply B
  rw [nel_det] at hdet
  rw [nel_trace] at htr
  rw [nel_trace]
  generalize (B 1).re = p at *
  generalize (B 1).im = u at *
  generalize (B Complex.I).im = v at *
  generalize (B Complex.I).re = m at *
  obtain ⟨d, hd⟩ : ∃ d, d = p * v - m * u := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = p + v := ⟨_, rfl⟩
  rw [← hd] at hdet
  rw [← hτ] at htr ⊢
  obtain ⟨α, hα⟩ : ∃ α, α = d + v ^ 2 + u ^ 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -(v * m + p * u) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = d + m ^ 2 + p ^ 2 := ⟨_, rfl⟩
  set Q : ℂ → ℝ := fun z => α * (z - z₀).re ^ 2 + 2 * β * ((z - z₀).re * (z - z₀).im) +
    γ * (z - z₀).im ^ 2 with hQ
  set g : ℂ → ℝ := fun z => (u / 2) * (z - z₀).re ^ 2 +
    2 * ((v - p) / 4) * ((z - z₀).re * (z - z₀).im) + (-m / 2) * (z - z₀).im ^ 2 with hg
  have hQs : ContDiff ℝ ∞ Q := nel_quad_contDiff z₀ α β γ
  have hgs : ContDiff ℝ ∞ g := nel_quad_contDiff z₀ _ _ _
  have hns : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hQd : ∀ z k, fderiv ℝ Q z k = 2 * (α * (z - z₀).re + β * (z - z₀).im) * k.re +
      2 * (β * (z - z₀).re + γ * (z - z₀).im) * k.im := fun z k => by
    rw [(nel_quad z₀ α β γ z).fderiv]; simp
  have hQlow : ∀ z, d * ‖z - z₀‖ ^ 2 ≤ Q z := fun z => by
    rw [hns]
    have := nel_alg_low p u v m (z - z₀).re (z - z₀).im
    rw [← hd, ← hα, ← hβ, ← hγ] at this
    exact this
  -- bounds
  obtain ⟨C₁, hC₁⟩ : ∃ c, c = |u / 2| + |(v - p) / 2| + |-m / 2| := ⟨_, rfl⟩
  have hre : ∀ w : ℂ, |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm
  have him : ∀ w : ℂ, |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hgb : ∀ z, |g z| ≤ C₁ * ‖z - z₀‖ ^ 2 := fun z => by
    have e1 : |(z - z₀).re ^ 2| ≤ ‖z - z₀‖ ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hre _) 2
    have e2 : |(z - z₀).im ^ 2| ≤ ‖z - z₀‖ ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (him _) 2
    have e3 : |(z - z₀).re * (z - z₀).im| ≤ ‖z - z₀‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hre _) (him _) (abs_nonneg _) (norm_nonneg _)
    have e4 : g z = (u / 2) * (z - z₀).re ^ 2 + ((v - p) / 2) * ((z - z₀).re * (z - z₀).im) +
        (-m / 2) * (z - z₀).im ^ 2 := by simp only [hg]; ring
    rw [e4]
    refine (abs_add_three _ _ _).trans ?_
    rw [hC₁, add_mul, add_mul]
    have key : ∀ a x : ℝ, |x| ≤ ‖z - z₀‖ ^ 2 → |a * x| ≤ |a| * ‖z - z₀‖ ^ 2 := fun a x hx => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    exact add_le_add (add_le_add (key _ _ e1) (key _ _ e3)) (key _ _ e2)
  obtain ⟨C₂, hC₂⟩ : ∃ c, c = 2 * (|α| + |β|) + 2 * (|β| + |γ|) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hQb : ∀ z k, |fderiv ℝ Q z k| ≤ C₂ * ‖z - z₀‖ * ‖k‖ := fun z k => by
    rw [hQd]
    have key : ∀ a b : ℝ, ∀ x : ℝ, |x| ≤ ‖k‖ →
        |2 * (a * (z - z₀).re + b * (z - z₀).im) * x| ≤ 2 * (|a| + |b|) * ‖z - z₀‖ * ‖k‖ := by
      intro a b x hx
      rw [abs_mul, abs_mul, abs_two]
      have : |a * (z - z₀).re + b * (z - z₀).im| ≤ (|a| + |b|) * ‖z - z₀‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, add_mul]
        gcongr
        · exact hre _
        · exact him _
      calc 2 * |a * (z - z₀).re + b * (z - z₀).im| * |x|
          ≤ 2 * ((|a| + |b|) * ‖z - z₀‖) * ‖k‖ := by gcongr
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add (key α β _ (hre k)) (key β γ _ (him k))).trans
      (le_of_eq ?_))
    rw [hC₂]; ring
  -- remainder
  obtain ⟨η, hη⟩ : ∃ c, c = d * τ / (C₂ + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hXd : HasFDerivAt X B z₀ := (hX.differentiable (by simp) z₀).hasFDerivAt
  have hrem : ∀ᶠ z in 𝓝 z₀, ‖X z - B (z - z₀)‖ ≤ η * ‖z - z₀‖ := by
    have := hXd.isLittleO.def hη0
    simpa [hX0] using this
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem hW hrem)
  obtain ⟨q, hq, hq1, hq2⟩ : ∃ q > 0, q < d * r ^ 2 ∧ C₁ * (q / d) < ε := by
    refine ⟨min (d * r ^ 2 / 2) (d * (ε / (2 * (C₁ + 1)))), by positivity, ?_, ?_⟩
    · refine (min_le_left _ _).trans_lt (half_lt_self (by positivity))
    · have h1 : min (d * r ^ 2 / 2) (d * (ε / (2 * (C₁ + 1)))) / d ≤ ε / (2 * (C₁ + 1)) := by
        rw [div_le_iff₀ hdet, mul_comm _ d]; exact min_le_right _ _
      refine (mul_le_mul_of_nonneg_left h1 hC₁0).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  have hnear : ∀ z, Q z ≤ q → z ∈ ball z₀ r := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    have := hQlow z
    exact lt_of_mul_lt_mul_left (by linarith) hdet.le
  -- cutoff
  set φ : ℝ → ℝ := fun x => Real.smoothTransition (2 - 3 * x / q) with hφ
  have hφs : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ1 : ∀ x, x ≤ q / 3 → φ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by
      have : 3 * x / q ≤ 1 := by rw [div_le_one hq]; linarith
      linarith)
  have hφ0 : ∀ x, 2 * q / 3 ≤ x → φ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 2 ≤ 3 * x / q := by rw [le_div_iff₀ hq]; linarith
      linarith)
  have hφn : ∀ x, 0 ≤ φ x := fun x => Real.smoothTransition.nonneg _
  have hφl : ∀ x, φ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  set h : ℂ → ℝ := fun z => φ (Q z) * g z with hh
  have hQ0 : Q z₀ = 0 := by simp [hQ]
  have hg0 : g z₀ = 0 := by simp [hg]
  have hhd : ∀ z k, fderiv ℝ h z k = φ (Q z) * ((2 * ((u / 2) * (z - z₀).re +
      ((v - p) / 4) * (z - z₀).im)) * k.re + (2 * (((v - p) / 4) * (z - z₀).re +
      (-m / 2) * (z - z₀).im)) * k.im) + g z * (deriv φ (Q z) * fderiv ℝ Q z k) := fun z k => by
    have h1 : HasFDerivAt (fun z => φ (Q z)) (deriv φ (Q z) • fderiv ℝ Q z) z :=
      (hφs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        (hQs.differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt h _ z := h1.mul (nel_quad z₀ (u / 2) ((v - p) / 4) (-m / 2) z)
    rw [h2.fderiv]
    simp [hg]
    ring
  have hrot : ∀ z, (⟨dt h z, -ds h z⟩ : ℂ) = ⟨φ (Q z) * (((v - p) / 2) * (z - z₀).re -
      m * (z - z₀).im) + g z * deriv φ (Q z) * (2 * (β * (z - z₀).re + γ * (z - z₀).im)),
      -(φ (Q z) * (u * (z - z₀).re + ((v - p) / 2) * (z - z₀).im) +
        g z * deriv φ (Q z) * (2 * (α * (z - z₀).re + β * (z - z₀).im)))⟩ := fun z => by
    apply Complex.ext
    · simp only [dt, hhd, hQd, Complex.I_re, Complex.I_im]; ring
    · simp only [ds, hhd, hQd, Complex.one_re, Complex.one_im]; ring
  refine ⟨h, Q, q, (hφs.comp hQs).mul hgs, hQs, hq, ?_, fun z hz => (hrW (hnear z hz)).1, ?_, ?_,
    by simp [hh, hg0], ContinuousLinearMap.ext fun k => by rw [hhd]; simp [hg0], hQ0, ?_, ?_⟩
  · refine (isCompact_closedBall z₀ r).of_isClosed_subset
      (isClosed_le hQs.continuous continuous_const) fun z hz => ball_subset_closedBall (hnear z hz)
  · have hsub : tsupport h ⊆ {z | Q z ≤ 2 * q / 3} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le hQs.continuous continuous_const)
      by_contra hcon
      exact hz (by simp only [hh]; rw [hφ0 _ (not_le.1 hcon).le, zero_mul])
    intro z hz
    have h1 : Q z ≤ 2 * q / 3 := hsub hz
    show Q z < q
    linarith
  · intro z
    by_cases hz : Q z ≤ q
    · have h1 : ‖z - z₀‖ ^ 2 ≤ q / d := by
        rw [le_div_iff₀ hdet, mul_comm]; exact (hQlow z).trans hz
      calc |h z| = φ (Q z) * |g z| := by rw [hh]; simp only [abs_mul, abs_of_nonneg (hφn _)]
        _ ≤ 1 * (C₁ * ‖z - z₀‖ ^ 2) :=
          mul_le_mul (hφl _) (hgb z) (abs_nonneg _) zero_le_one
        _ ≤ C₁ * (q / d) := by rw [one_mul]; gcongr
        _ < ε := hq2
    · have : h z = 0 := by simp only [hh]; rw [hφ0 _ (by linarith [not_le.1 hz]), zero_mul]
      rw [this, abs_zero]; exact hε
  · intro z hz hne
    have hw : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hQp : 0 < Q z := lt_of_lt_of_le (by positivity) (hQlow z)
    have hr1 : ‖X z - B (z - z₀)‖ ≤ η * ‖z - z₀‖ := (hrW (hnear z hz)).2
    have hR : |fderiv ℝ Q z (X z - B (z - z₀))| < d * τ * ‖z - z₀‖ ^ 2 := by
      refine (hQb z _).trans_lt ?_
      calc C₂ * ‖z - z₀‖ * ‖X z - B (z - z₀)‖ ≤ C₂ * ‖z - z₀‖ * (η * ‖z - z₀‖) := by gcongr
        _ = C₂ * η * ‖z - z₀‖ ^ 2 := by ring
        _ < d * τ * ‖z - z₀‖ ^ 2 := by
          have : C₂ * η < d * τ := by
            rw [hη, mul_div_assoc', div_lt_iff₀ (by positivity)]
            have : 0 < d * τ := by positivity
            nlinarith
          gcongr
    have hR' := (abs_lt.1 hR).1
    have hBQ : fderiv ℝ Q z (B (z - z₀)) = 2 * d * τ * ‖z - z₀‖ ^ 2 := by
      have := nel_alg_lin p u v m (z - z₀).re (z - z₀).im
      rw [← hd, ← hα, ← hβ, ← hγ, ← hτ] at this
      rw [hQd, hBw, hns]; exact this
    have hXQ : fderiv ℝ Q z (X z) =
        fderiv ℝ Q z (B (z - z₀)) + fderiv ℝ Q z (X z - B (z - z₀)) := by
      rw [← map_add]; congr 1; ring
    have hYQ : fderiv ℝ Q z (⟨dt h z, -ds h z⟩ : ℂ) =
        φ (Q z) * (τ * Q z - 2 * d * τ * ‖z - z₀‖ ^ 2) := by
      have := nel_alg_rot p u v m (z - z₀).re (z - z₀).im (φ (Q z)) (g z * deriv φ (Q z))
      rw [← hd, ← hα, ← hβ, ← hγ, ← hτ] at this
      rw [hrot, hQd, hns]; exact this
    have hpos : 0 < d * τ * ‖z - z₀‖ ^ 2 := by positivity
    refine ⟨hQp, by rw [hXQ, hBQ]; linarith, ?_⟩
    rw [map_add, hYQ, hXQ, hBQ]
    have h1 : d * τ * ‖z - z₀‖ ^ 2 ≤ τ * Q z := by
      have := mul_le_mul_of_nonneg_left (hQlow z) htr.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (hφn (Q z))
    have h3 := mul_le_mul_of_nonneg_right (hφl (Q z)) hpos.le
    linarith
  · have hev : (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) =ᶠ[𝓝 z₀]
        fun z => X z + ((τ / 2) • ContinuousLinearMap.id ℝ ℂ - B) (z - z₀) := by
      have : ∀ᶠ z in 𝓝 z₀, Q z < q / 3 :=
        hQs.continuous.continuousAt.eventually_lt continuousAt_const (by rw [hQ0]; positivity)
      filter_upwards [this] with z hz
      have hdφ : deriv φ (Q z) = 0 := by
        have : φ =ᶠ[𝓝 (Q z)] fun _ => 1 := by
          filter_upwards [gt_mem_nhds hz] with x hx using hφ1 x (le_of_lt hx)
        rw [this.deriv_eq, deriv_const]
      rw [hrot, hdφ, hφ1 _ hz.le, ContinuousLinearMap.sub_apply, hBw]
      congr 1
      apply Complex.ext
      · simp [hτ]; ring
      · simp [hτ]; ring
    rw [hev.fderiv_eq]
    have h2 := hXd.add (((τ / 2) • ContinuousLinearMap.id ℝ ℂ - B).hasFDerivAt.comp z₀
      ((hasFDerivAt_id z₀).sub_const z₀))
    refine h2.fderiv.trans (ContinuousLinearMap.ext fun k => ?_)
    simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ fderiv ℝ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ =
        (LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) / 2) • ContinuousLinearMap.id ℝ ℂ :=
  exists_exact_change_fderiv_eq_smul_id_aux X hX z₀ hX0 htr hdet W hW ε hε

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A planar source and a small exact change that makes its linear part a multiple of the identity.
Let `X` be a smooth vector field on `ℂ` with a zero at `z₀` whose linearization has positive trace and
positive determinant, let `W` be a neighbourhood of `z₀` and `ε > 0`. There are smooth functions `h, Q` on `ℂ`
and `q > 0` such that `N = {Q ≤ q}` is compact and contained in `W`, `h` is supported in `{Q < q}`, `|h| < ε`,
`h z₀ = 0`, `dh(z₀) = 0` and `Q z₀ = 0`. Write `Y = X + (∂ₜh, -∂ₛh)`. At every point `z ≠ z₀` of `N`, `Q z > 0` and the
derivatives of `Q` along `X` and along `Y` are positive. The linearization of `Y` at `z₀` is `τ/2` times the
identity, where `τ` is the trace of the linearization of `X`. -/
theorem exists_exact_change_fderiv_eq_smul_id (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (z₀ : ℂ) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h Q : ℂ → ℝ) (q : ℝ), ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Q ∧ 0 < q ∧
      IsCompact {z | Q z ≤ q} ∧ {z | Q z ≤ q} ⊆ W ∧ tsupport h ⊆ {z | Q z < q} ∧
      (∀ z, |h z| < ε) ∧ h z₀ = 0 ∧ fderiv ℝ h z₀ = 0 ∧ Q z₀ = 0 ∧
      (∀ z, Q z ≤ q → z ≠ z₀ → 0 < Q z ∧ 0 < fderiv ℝ Q z (X z) ∧
        0 < fderiv ℝ Q z (X z + (⟨dt h z, -ds h z⟩ : ℂ))) ∧
      fderiv ℝ (fun z => X z + (⟨dt h z, -ds h z⟩ : ℂ)) z₀ =
        (LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ) / 2) • ContinuousLinearMap.id ℝ ℂ := by
  first
  | exact _root_.solution X hX z₀ hX0 htr hdet W hW ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
