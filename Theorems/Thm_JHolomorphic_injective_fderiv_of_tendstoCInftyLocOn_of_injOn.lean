import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind_of_norm_dbar_le
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_norm_dbar_le
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Theorems.Thm_FiniteEnergyPlane_exists_eq_zero_of_hasLoopWind_of_norm_sub_lt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Theorems.Thm_JHolomorphic_exists_factorization_of_lipschitzOnWith_norm_dbar_le
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theorems.Thm_JHolomorphic_exists_holomorphic_norm_comparable_of_norm_dbar_le
import Theorems.Thm_JHolomorphic_eventuallyEq_zero_of_forall_norm_le_pow
import Theorems.Thm_JHolomorphic_exists_foliation_chart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

section


section
namespace InjLim
open Metric Filter Topology FiniteEnergyPlane
open scoped ContDiff

private structure Belt (R : ℝ) (f : ℂ → ℂ) (μ : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball 0 R)
  smu : ContDiffOn ℝ ∞ μ (ball 0 R)
  sq : ∀ w ∈ ball (0:ℂ) R, ∀ x, μ w (μ w x) = -x
  near : ∀ w ∈ ball (0:ℂ) R, ∀ x, ‖μ w x - Complex.I * x‖ ≤ (1/4) * ‖x‖
  eq : ∀ w ∈ ball (0:ℂ) R, fderiv ℝ f w 1 + μ w (fderiv ℝ f w Complex.I) = 0

private def LocWind (F : ℂ → ℂ) (w : ℂ) (k : ℤ) : Prop :=
  ∃ r > (0:ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t => F (w + ccwLoop ρ t)) k

private lemma LocWind.unique {F : ℂ → ℂ} {w : ℂ} {k k' : ℤ} (h : LocWind F w k) (h' : LocWind F w k') :
    k = k' := by
  obtain ⟨r, hr, H⟩ := h
  obtain ⟨r', hr', H'⟩ := h'
  have hm : 0 < min r r' := lt_min hr hr'
  exact hasLoopWind_unique (H (min r r' / 2) ⟨by linarith, by linarith [min_le_left r r']⟩)
    (H' (min r r' / 2) ⟨by linarith, by linarith [min_le_right r r']⟩)

private lemma norm_ccwLoop {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : ‖ccwLoop ρ t‖ = ρ := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

private lemma ccwLoop_ne {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : ccwLoop ρ t ≠ 0 := by
  rw [← norm_pos_iff, norm_ccwLoop hρ.le]; exact hρ

private lemma continuous_ccwLoop (ρ : ℝ) : Continuous (ccwLoop ρ) := by
  unfold ccwLoop; fun_prop

private lemma periodic_ccwLoop (ρ : ℝ) : Function.Periodic (ccwLoop ρ) 1 := by
  intro t
  unfold ccwLoop
  have : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma wind_leash {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k) (hf : Continuous f)
    (hper : Function.Periodic f 1) (h : ∀ t, ‖f t - g t‖ < ‖g t‖) : HasLoopWind f k := by
  refine hasLoopWind_of_re_conj_mul_pos hg hf hper fun t => ?_
  have h1 : (starRingEnd ℂ (g t) * f t) = (‖g t‖ ^ 2 : ℝ) + starRingEnd ℂ (g t) * (f t - g t) := by
    have : starRingEnd ℂ (g t) * g t = (‖g t‖ ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_sub, this]; ring
  rw [h1, Complex.add_re, Complex.ofReal_re]
  have h2 : |(starRingEnd ℂ (g t) * (f t - g t)).re| ≤ ‖g t‖ * ‖f t - g t‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
  have h3 : 0 < ‖g t‖ := lt_of_le_of_lt (norm_nonneg _) (h t)
  have := (abs_le.1 h2).1
  nlinarith [h t]

private lemma conj_split (G F : ℂ) :
    starRingEnd ℂ G * F = (2 * ‖F‖ ^ 2 : ℝ) + starRingEnd ℂ (G - 2 * F) * F := by
  have h : starRingEnd ℂ F * F = (‖F‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : starRingEnd ℂ (2:ℂ) = 2 := Complex.conj_ofNat 2
  rw [map_sub, map_mul, h2]
  push_cast at h ⊢
  linear_combination 2 * h

private lemma wind_const {c : ℂ} (hc : c ≠ 0) : HasLoopWind (fun _ => c) 0 := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => c.arg, continuous_const, fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

private lemma wind_const_pow {c : ℂ} (hc : c ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (M : ℕ) :
    HasLoopWind (fun t => c * ccwLoop ρ t ^ M) M := by
  have h := hasLoopWind_mul (wind_const (c := c * (ρ:ℂ) ^ M)
    (mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast hρ.ne')))) (hasLoopWind_ccwLoop_pow M)
  rw [zero_add] at h
  convert h using 2 with t
  unfold ccwLoop
  push_cast
  ring

/-- the frame `x ↦ x - i μ x` -/
private lemma Belt.frame {R : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) R) (x : ℂ) : ‖(x - Complex.I * μ w x) - 2 * x‖ ≤ (1/4) * ‖x‖ := by
  have : (x - Complex.I * μ w x) - 2 * x = -Complex.I * (μ w x - Complex.I * x) := by
    linear_combination (-x) * Complex.I_sq
  rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact h.near w hw x

private lemma Belt.dbar_le {R R2 : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) (hR2 : R2 < R)
    (c : ℂ) : ∃ M, ∀ w ∈ ball (0:ℂ) R2,
      ‖fderiv ℝ (fun w => (f w - c) - Complex.I * μ w (f w - c)) w 1 + Complex.I *
        fderiv ℝ (fun w => (f w - c) - Complex.I * μ w (f w - c)) w Complex.I‖
        ≤ M * ‖(f w - c) - Complex.I * μ w (f w - c)‖ := by
  have hsub : closedBall (0:ℂ) R2 ⊆ ball 0 R := closedBall_subset_ball hR2
  have hc : ContinuousOn (fun w => ‖fderiv ℝ μ w‖) (closedBall 0 R2) :=
    ((h.smu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub).norm
  obtain ⟨C, hC'⟩ := (isCompact_closedBall (0:ℂ) R2).exists_bound_of_continuousOn hc
  have hC : ∀ w ∈ closedBall (0:ℂ) R2, ‖fderiv ℝ μ w‖ ≤ C := fun w hw => (le_abs_self _).trans (hC' w hw)
  refine ⟨2 * C, fun w hw => ?_⟩
  have hwR : w ∈ ball (0:ℂ) R := hsub (ball_subset_closedBall hw)
  have hCw := hC w (ball_subset_closedBall hw)
  have hC0 : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans hCw
  have hf : DifferentiableAt ℝ f w :=
    (h.smooth.contDiffAt (isOpen_ball.mem_nhds hwR)).differentiableAt (by simp)
  have hμ : DifferentiableAt ℝ μ w :=
    (h.smu.contDiffAt (isOpen_ball.mem_nhds hwR)).differentiableAt (by simp)
  set F := f w - c with hF
  have hd : HasFDerivAt (fun w => (f w - c) - Complex.I * μ w (f w - c))
      (fderiv ℝ f w - Complex.I • ((μ w).comp (fderiv ℝ f w) + (fderiv ℝ μ w).flip F)) w := by
    have h1 : HasFDerivAt (fun w => f w - c) (fderiv ℝ f w) w := hf.hasFDerivAt.sub_const c
    have h2 := hμ.hasFDerivAt.clm_apply h1
    exact h1.sub (h2.const_mul Complex.I)
  rw [hd.fderiv]
  have he := h.eq w hwR
  have hs := h.sq w hwR (fderiv ℝ f w Complex.I)
  have h1 : fderiv ℝ f w 1 = - μ w (fderiv ℝ f w Complex.I) := eq_neg_of_add_eq_zero_left he
  have e : (fderiv ℝ f w - Complex.I • ((μ w).comp (fderiv ℝ f w) + (fderiv ℝ μ w).flip F)) 1
      + Complex.I * (fderiv ℝ f w - Complex.I • ((μ w).comp (fderiv ℝ f w)
        + (fderiv ℝ μ w).flip F)) Complex.I
      = - Complex.I * fderiv ℝ μ w 1 F + fderiv ℝ μ w Complex.I F := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [h1, map_neg, hs]
    linear_combination (-(μ w (fderiv ℝ f w Complex.I)) - fderiv ℝ μ w Complex.I F) * Complex.I_sq
  rw [e]
  have b1 : ‖fderiv ℝ μ w 1 F‖ ≤ C * ‖F‖ := by
    refine ((fderiv ℝ μ w 1).le_opNorm F).trans ?_
    gcongr
    refine ((fderiv ℝ μ w).le_opNorm 1).trans ?_
    simpa using hCw
  have b2 : ‖fderiv ℝ μ w Complex.I F‖ ≤ C * ‖F‖ := by
    refine ((fderiv ℝ μ w Complex.I).le_opNorm F).trans ?_
    gcongr
    refine ((fderiv ℝ μ w).le_opNorm Complex.I).trans ?_
    simpa using hCw
  have b3 := h.frame hwR F
  have b4 : ‖F‖ ≤ ‖F - Complex.I * μ w F‖ := by
    have := norm_sub_norm_le (2 * F) (F - Complex.I * μ w F)
    rw [norm_sub_rev (2 * F), norm_mul] at this
    norm_num at this
    linarith [norm_nonneg F]
  calc _ ≤ ‖- Complex.I * fderiv ℝ μ w 1 F‖ + ‖fderiv ℝ μ w Complex.I F‖ := norm_add_le _ _
    _ ≤ C * ‖F‖ + C * ‖F‖ := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact add_le_add b1 b2
    _ = 2 * C * ‖F‖ := by ring
    _ ≤ _ := by gcongr

private lemma Belt.local_zero {R R1 : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) (hR1 : R1 < R)
    {c w₀ : ℂ} (hw₀ : ‖w₀‖ < R1) (hc : f w₀ = c) (hne : ∀ w, ‖w‖ = R1 → f w ≠ c) :
    (∀ᶠ w in 𝓝[≠] w₀, f w ≠ c) ∧ ∃ m : ℕ, 1 ≤ m ∧ LocWind (fun w => f w - c) w₀ m := by
  set R2 := (R1 + R) / 2
  have h12 : R1 < R2 := by simp only [R2]; linarith
  have h2R : R2 < R := by simp only [R2]; linarith
  have hR10 : 0 < R1 := (norm_nonneg _).trans_lt hw₀
  obtain ⟨M, hM⟩ := h.dbar_le h2R c
  set g : ℂ → ℂ := fun w => (f w - c) - Complex.I * μ w (f w - c) with hg
  have hsub : ball (0:ℂ) R2 ⊆ ball 0 R := ball_subset_ball h2R.le
  have hgs : ContDiffOn ℝ ∞ g (ball 0 R2) := by
    have h1 : ContDiffOn ℝ ∞ (fun w => f w - c) (ball 0 R2) :=
      (h.smooth.mono hsub).sub contDiffOn_const
    exact h1.sub (contDiffOn_const.mul ((h.smu.mono hsub).clm_apply h1))
  have hg0 : ∀ w ∈ ball (0:ℂ) R2, g w = 0 ↔ f w = c := by
    intro w hw
    constructor
    · intro h0
      have := h.frame (hsub hw) (f w - c)
      change ‖g w - _‖ ≤ _ at this
      rw [h0, zero_sub, norm_neg, norm_mul] at this
      norm_num at this
      have h3 : ‖f w - c‖ = 0 := by linarith [norm_nonneg (f w - c)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
    · intro h0; simp [hg, h0]
  have hw2 : w₀ ∈ ball (0:ℂ) R2 := by simpa using hw₀.trans h12
  have hiso : ∀ᶠ w in 𝓝[≠] w₀, g w ≠ 0 := by
    rcases eq_zero_or_eventually_ne_zero_of_norm_dbar_le g (ball 0 R2) isOpen_ball
      (convex_ball _ _).isPreconnected hgs M hM with h0 | h0
    · have hr : (R1:ℂ) ∈ ball (0:ℂ) R2 := by simpa [abs_of_pos hR10] using h12
      exact absurd ((hg0 _ hr).1 (h0 _ hr)) (hne _ (by simp [abs_of_pos hR10]))
    · exact h0 w₀ hw2
  have hb2 : ∀ᶠ w in 𝓝 w₀, w ∈ ball (0:ℂ) R2 := isOpen_ball.mem_nhds hw2
  refine ⟨?_, ?_⟩
  · filter_upwards [hiso, hb2.filter_mono nhdsWithin_le_nhds] with w h1 h2 h3
    exact h1 ((hg0 w h2).2 h3)
  · rw [eventually_nhdsWithin_iff] at hiso
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 (hiso.and hb2)
    obtain ⟨m, hm, r, hr, H⟩ := exists_hasLoopWind_of_norm_dbar_le g (ball w₀ ε) isOpen_ball
      (hgs.mono fun w hw => (hεs w hw).2) M (fun z hz => hM z (hεs z hz).2) w₀ (mem_ball_self hε)
      ((hg0 _ hw2).2 hc) (fun z hz h0 => by
        by_contra hne'
        exact (hεs z hz).1 hne' h0)
    refine ⟨m, hm, min r ε, lt_min hr hε, fun ρ hρ => ?_⟩
    have hρ1 : ρ < r := hρ.2.trans_le (min_le_left _ _)
    have hρ2 : ρ < ε := hρ.2.trans_le (min_le_right _ _)
    have hmem : ∀ t, w₀ + ccwLoop ρ t ∈ ball w₀ ε := fun t => by
      simp [norm_ccwLoop hρ.1.le, hρ2]
    refine hasLoopWind_of_re_conj_mul_pos (H ρ ⟨hρ.1, hρ1⟩) ?_ ?_ fun t => ?_
    · refine Continuous.sub ?_ continuous_const
      exact (h.smooth.continuousOn.mono hsub).comp_continuous
        (continuous_const.add (continuous_ccwLoop ρ)) fun t => (hεs _ (hmem t)).2
    · intro t; simp only [periodic_ccwLoop ρ t]
    · set w := w₀ + ccwLoop ρ t
      have hwm := hεs w (hmem t)
      have hwne : w ≠ w₀ := by simp [w, ccwLoop_ne hρ.1 t]
      have hF : f w - c ≠ 0 := fun h0 => hwm.1 hwne ((hg0 w hwm.2).2 (sub_eq_zero.1 h0))
      have hfr := h.frame (hsub hwm.2) (f w - c)
      change ‖g w - _‖ ≤ _ at hfr
      set F := f w - c
      have hpos : 0 < ‖F‖ := norm_pos_iff.2 hF
      have e1 : starRingEnd ℂ (g w) * F = (2 * ‖F‖ ^ 2 : ℝ) + starRingEnd ℂ (g w - 2 * F) * F :=
        conj_split (g w) F
      change 0 < (starRingEnd ℂ (g w) * F).re
      rw [e1, Complex.add_re, Complex.ofReal_re]
      have h2 : |(starRingEnd ℂ (g w - 2 * F) * F).re| ≤ (1/4 * ‖F‖) * ‖F‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]; gcongr
      have := (abs_le.1 h2).1
      nlinarith

private lemma Belt.locWind_one {R : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0:ℂ) R) (hd : fderiv ℝ f w₀ ≠ 0) :
    LocWind (fun w => f w - f w₀) w₀ 1 := by
  set L := fderiv ℝ f w₀
  set a := L 1 with ha
  have he := h.eq w₀ hw₀
  have hdec : ∀ x : ℂ, L x = x.re * a + x.im * L Complex.I := by
    intro x
    have : x = x.re • (1:ℂ) + x.im • Complex.I := by simp [Complex.re_add_im]
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h1 : ‖a + Complex.I * L Complex.I‖ ≤ 1/4 * ‖L Complex.I‖ := by
    have := h.near w₀ hw₀ (L Complex.I)
    have e : a + Complex.I * L Complex.I = -(μ w₀ (L Complex.I) - Complex.I * L Complex.I) := by
      linear_combination he
    rw [e, norm_neg]; exact this
  have h2 : ‖L Complex.I‖ ≤ 4/3 * ‖a‖ := by
    have := norm_sub_norm_le (Complex.I * L Complex.I) (-a)
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, sub_neg_eq_add, add_comm (Complex.I * _)] at this
    linarith
  have ha0 : a ≠ 0 := by
    intro h0
    apply hd
    have hI : L Complex.I = 0 := by
      rw [h0, norm_zero, mul_zero] at h2; exact norm_le_zero_iff.1 h2
    ext x
    rw [hdec x, h0, hI]; simp
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have h3 : ∀ x, ‖L x - a * x‖ ≤ 1/3 * ‖a‖ * ‖x‖ := by
    intro x
    have : L x - a * x = x.im * (-Complex.I * (a + Complex.I * L Complex.I)) := by
      rw [hdec]
      nth_rewrite 3 [← Complex.re_add_im x]
      linear_combination ((x.im:ℂ) * L Complex.I) * Complex.I_sq
    rw [this, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    have hx : ‖x.im‖ ≤ ‖x‖ := Complex.abs_im_le_norm x
    calc _ ≤ ‖x‖ * (1/4 * (4/3 * ‖a‖)) := by gcongr; linarith
      _ = _ := by ring
  have hf : HasFDerivAt f L w₀ :=
    ((h.smooth.contDiffAt (isOpen_ball.mem_nhds hw₀)).differentiableAt (by simp)).hasFDerivAt
  have hlo := hf.isLittleO.def (c := 1/3 * ‖a‖) (by positivity)
  have hcont : ∀ᶠ w in 𝓝 w₀, w ∈ ball (0:ℂ) R := isOpen_ball.mem_nhds hw₀
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 (hlo.and hcont)
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  have hmem : ∀ t, w₀ + ccwLoop ρ t ∈ ball w₀ ε := fun t => by
    simp [norm_ccwLoop hρ.1.le, hρ.2]
  have hw := wind_const_pow ha0 hρ.1 1
  simp only [pow_one, Nat.cast_one] at hw
  refine wind_leash hw ?_ ?_ fun t => ?_
  · refine Continuous.sub ?_ continuous_const
    exact h.smooth.continuousOn.comp_continuous
      (continuous_const.add (continuous_ccwLoop ρ)) fun t => (hεs _ (hmem t)).2
  · intro t; simp only [periodic_ccwLoop ρ t]
  · have h4 := (hεs _ (hmem t)).1
    simp only [add_sub_cancel_left] at h4
    have h5 := h3 (ccwLoop ρ t)
    have hx : 0 < ‖ccwLoop ρ t‖ := norm_pos_iff.2 (ccwLoop_ne hρ.1 t)
    have : f (w₀ + ccwLoop ρ t) - f w₀ - a * ccwLoop ρ t =
      (f (w₀ + ccwLoop ρ t) - f w₀ - L (ccwLoop ρ t)) + (L (ccwLoop ρ t) - a * ccwLoop ρ t) := by ring
    rw [this, norm_mul]
    refine (norm_add_le _ _).trans_lt ?_
    have : 0 < ‖a‖ * ‖ccwLoop ρ t‖ := by positivity
    linarith

open Classical in
/-- local degree of `f` at `w` -/
private noncomputable def mult (f : ℂ → ℂ) (w : ℂ) : ℕ :=
  if h : ∃ k : ℕ, LocWind (fun w' => f w' - f w) w k then h.choose else 0

private lemma mult_eq {f : ℂ → ℂ} {w : ℂ} {k : ℕ} (h : LocWind (fun w' => f w' - f w) w k) :
    mult f w = k := by
  have h' : ∃ k : ℕ, LocWind (fun w' => f w' - f w) w k := ⟨k, h⟩
  unfold mult
  rw [dif_pos h']
  exact_mod_cast h'.choose_spec.unique h

/-- the roots of `f = c` in the disc of radius `R1` -/
private def roots (R1 : ℝ) (f : ℂ → ℂ) (c : ℂ) : Set ℂ := {w | ‖w‖ < R1 ∧ f w = c}

private lemma Belt.mult_spec {R R1 : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) (hR1 : R1 < R)
    {c w₀ : ℂ} (hw₀ : w₀ ∈ roots R1 f c) (hne : ∀ w, ‖w‖ = R1 → f w ≠ c) :
    1 ≤ mult f w₀ ∧ LocWind (fun w => f w - c) w₀ (mult f w₀) ∧
      (fderiv ℝ f w₀ ≠ 0 → mult f w₀ = 1) := by
  obtain ⟨-, m, hm, H⟩ := h.local_zero hR1 hw₀.1 hw₀.2 hne
  have h1 : mult f w₀ = m := mult_eq (by rw [hw₀.2]; exact H)
  refine ⟨h1 ▸ hm, h1 ▸ H, fun hd => mult_eq ?_⟩
  have := h.locWind_one (w₀ := w₀) (by simpa using hw₀.1.trans hR1) hd
  exact_mod_cast this

private lemma Belt.finite_roots {R R1 : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) (hR1 : R1 < R)
    {c : ℂ} (hne : ∀ w, ‖w‖ = R1 → f w ≠ c) : (roots R1 f c).Finite := by
  have hcomp : IsCompact (closedBall (0:ℂ) R1) := isCompact_closedBall _ _
  have hfc : ContinuousOn f (closedBall 0 R1) :=
    h.smooth.continuousOn.mono (closedBall_subset_ball hR1)
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact hcomp
    (fun w hw => by simpa using hw.1.le)
  have hx1 : ‖x‖ ≤ R1 := by simpa using hx
  have hfreq : ∃ᶠ w in 𝓝[≠] x, w ∈ roots R1 f c := accPt_iff_frequently_nhdsNE.1 hacc
  have hxR : x ∈ ball (0:ℂ) R := by simpa using hx1.trans_lt hR1
  have hfx : f x = c := by
    have ht : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
      (h.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hxR)).tendsto.mono_left nhdsWithin_le_nhds
    by_contra hne'
    have := ht.eventually_ne hne'
    exact hfreq (this.mono fun w hw hw' => hw hw'.2)
  have hxlt : ‖x‖ < R1 := lt_of_le_of_ne hx1 fun h0 => hne x h0 hfx
  exact hfreq ((h.local_zero hR1 hxlt hfx hne).1.mono fun w hw hw' => hw hw'.2)

/-- cluster lemma -/
private lemma Belt.sum_mult {R R1 : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) (hR1 : R1 < R)
    {c : ℂ} (hne : ∀ w, ‖w‖ = R1 → f w ≠ c) {w₀ : ℂ} {s : ℝ} (hs : 0 < s)
    (hsub : closedBall w₀ s ⊆ ball 0 R1) (hbd : ∀ w, dist w w₀ = s → f w ≠ c) {k : ℕ}
    (hk : HasLoopWind (fun t => f (w₀ + ccwLoop s t) - c) k) (Z : Finset ℂ)
    (hZ : ∀ w, w ∈ Z ↔ w ∈ roots R1 f c ∧ w ∈ ball w₀ s) :
    ∑ w ∈ Z, mult f w = k := by
  have hsub' : closedBall w₀ s ⊆ ball 0 R := hsub.trans (ball_subset_ball hR1.le)
  have key := hasLoopWind_ccwLoop_eq_sum (fun w => f w - c) Z w₀ s hs
    (fun p hp => ((hZ p).1 hp).2)
    (((h.smooth.continuousOn.mono hsub').sub continuousOn_const).mono Set.diff_subset)
    (fun z hz h0 => hz.2 (by
      have hfz : f z = c := sub_eq_zero.1 h0
      refine Finset.mem_coe.2 ((hZ z).2 ⟨⟨by simpa using hsub hz.1, hfz⟩, ?_⟩)
      exact mem_ball.2 (lt_of_le_of_ne hz.1 fun h1 => hbd z h1 hfz)))
    (fun w => (mult f w : ℤ)) (fun p hp => (h.mult_spec hR1 ((hZ p).1 hp).1 hne).2.1)
  have := hasLoopWind_unique key hk
  exact_mod_cast this

end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics
open scoped ContDiff

/-- all derivatives of order `< N` vanish at `0` -/
private def Flat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (N : ℕ) (f : ℂ → F) : Prop :=
  ∀ k < N, iteratedFDeriv ℝ k f 0 = 0

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma flat_succ_iff {N : ℕ} {f : ℂ → F} : Flat (N+1) f ↔ f 0 = 0 ∧ Flat N (fderiv ℝ f) := by
  constructor
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · have := h 0 (Nat.succ_pos _)
      rw [← norm_eq_zero, norm_iteratedFDeriv_zero] at this
      exact norm_eq_zero.1 this
    · rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, h (k+1) (by omega), norm_zero]
  · rintro ⟨h0, h⟩ k hk
    rcases k with _ | k
    · rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h0, norm_zero]
    · rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, h k (by omega), norm_zero]

private lemma flat_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {N : ℕ} {f : ℂ → F}
    (hf : ContDiffAt ℝ ∞ f 0) (h : Flat N f) (L : F →L[ℝ] G) : Flat N (fun z => L (f z)) := by
  intro k hk
  have := L.iteratedFDeriv_comp_left (hf.of_le (by exact_mod_cast le_top)) (i := k) le_rfl
  change iteratedFDeriv ℝ k (⇑L ∘ f) 0 = 0
  rw [this, h k hk]
  ext; simp

private lemma contDiffAt_fderiv {f : ℂ → F} (hf : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 :=
  hf.fderiv_right (by simp)

end

private lemma isBigO_of_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {N : ℕ}
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ f z) (h0 : f 0 = 0)
    (h : fderiv ℝ f =O[𝓝 0] fun z => ‖z‖ ^ N) : f =O[𝓝 0] fun z => ‖z‖ ^ (N+1) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 (hC.bound.and hd)
  refine IsBigO.of_bound C ?_
  filter_upwards [ball_mem_nhds (0:ℂ) hε] with z hz
  have hseg : ∀ x ∈ segment ℝ (0:ℂ) z, ‖x‖ ≤ ‖z‖ := fun x hx => by
    have := (convex_closedBall (0:ℂ) ‖z‖).segment_subset (by simp) (by simp) hx
    simpa using this
  have hz' : ‖z‖ < ε := by simpa using hz
  have := (convex_segment (0:ℂ) z).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (C := C * ‖z‖ ^ N)
    (fun x hx => (H x (by simpa using (hseg x hx).trans_lt hz')).2)
    (fun x hx => by
      have h1 := (H x (by simpa using (hseg x hx).trans_lt hz')).1
      rw [norm_pow, norm_norm] at h1
      exact h1.trans (by gcongr; exact hseg x hx))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [h0, sub_zero, sub_zero] at this
  rw [norm_pow, norm_norm, pow_succ, ← mul_assoc]
  exact this

private lemma eventually_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
    (hf : ContDiffAt ℝ ∞ f 0) : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ f z := by
  have : ∀ᶠ z in 𝓝 (0:ℂ), ContDiffAt ℝ 1 f z :=
    (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  exact this.mono fun z hz => hz.differentiableAt (by simp)

private lemma isBigO_of_flat : ∀ (N : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F},
    ContDiffAt ℝ ∞ f 0 → Flat N f → f =O[𝓝 0] fun z => ‖z‖ ^ N := by
  intro N
  induction N with
  | zero =>
    intro F _ _ f hf _
    simpa using hf.continuousAt.isBigO_one ℝ
  | succ N ih =>
    intro F _ _ f hf h
    obtain ⟨h0, h1⟩ := flat_succ_iff.1 h
    exact isBigO_of_fderiv (eventually_diff hf) h0 (ih (contDiffAt_fderiv hf) h1)

private lemma flat_bilin {f : ℂ → ℂ →L[ℝ] ℂ} {g : ℂ → ℂ} {N : ℕ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (hf0 : f 0 = 0) (h : Flat N g) : Flat (N+1) (fun z => f z (g z)) := by
  intro k hk
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := (k:ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := (k:ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨s, hs, hso, h0s⟩ := _root_.mem_nhds_iff.1 (inter_mem hu hv)
  have := (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℂ)).norm_iteratedFDerivWithin_le_of_bilinear
    (hfu.mono (hs.trans Set.inter_subset_left)) (hgv.mono (hs.trans Set.inter_subset_right))
    hso.uniqueDiffOn h0s (n := k) le_rfl
  rw [← norm_le_zero_iff]
  simp only [iteratedFDerivWithin_of_isOpen _ hso h0s] at this
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_eq_zero, mul_zero]
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDeriv_zero, hf0]; simp
  · rw [h (k - i) (by simp at hi; omega)]; simp

private lemma flat_congr {f g : ℂ → ℂ} {N : ℕ} (h : f =ᶠ[𝓝 0] g) (hf : Flat N f) : Flat N g := by
  intro k hk
  rw [← (h.iteratedFDeriv ℝ k).eq_of_nhds]; exact hf k hk

/-- `∂ₛf + i ∂ₜf` -/
private noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I

private lemma contDiffAt_dbar {f : ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ ∞ (dbar f) 0 := by
  have h := contDiffAt_fderiv hf
  exact (h.clm_apply contDiffAt_const).add (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

private lemma dbar_partial {f : ℂ → ℂ} (hf : ContDiffAt ℝ ∞ f 0) :
    (fun z => fderiv ℝ (dbar f) z 1) =ᶠ[𝓝 0] dbar (fun z => fderiv ℝ f z 1) := by
  have h2 : ∀ᶠ z in 𝓝 (0:ℂ), ContDiffAt ℝ 2 f z :=
    (hf.of_le (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))).eventually (by simp)
  filter_upwards [h2] with z hz
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hs : IsSymmSndFDerivAt ℝ f z := hz.isSymmSndFDerivAt (by simp)
  have e : ∀ v : ℂ, HasFDerivAt (fun z => fderiv ℝ f z v) ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
    intro v
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simpa using this
  have e1 : HasFDerivAt (dbar f) ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
      Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I) z :=
    (e 1).add ((e Complex.I).const_mul Complex.I)
  rw [e1.fderiv, dbar, (e 1).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs.eq 1 Complex.I]

private lemma clm_eq (L : ℂ →L[ℝ] ℂ) : L = ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM (L 1)
    + ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM (L Complex.I) := by
  ext x
  have : x = x.re • (1:ℂ) + x.im • Complex.I := by simp [Complex.re_add_im]
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]
  simp

private lemma asym_aux : ∀ (N : ℕ) (f : ℂ → ℂ), ContDiffAt ℝ ∞ f 0 → Flat N f → Flat N (dbar f) →
    ∃ a : ℂ, (fun z => f z - a * z ^ N) =O[𝓝 0] (fun z => ‖z‖ ^ (N+1)) ∧ (a = 0 → Flat (N+1) f) ∧
      ∀ n, N = n + 1 → (fun z => fderiv ℝ f z - ContinuousLinearMap.mul ℝ ℂ ((N:ℂ) * a * z ^ n))
        =O[𝓝 0] (fun z => ‖z‖ ^ N) := by
  intro N
  induction N with
  | zero =>
    intro f hf _ _
    refine ⟨f 0, ?_, fun h0 => ?_, fun n hn => by omega⟩
    · have := (hf.differentiableAt (by simp)).hasFDerivAt.isBigO_sub
      simpa using this.norm_right
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h0, norm_zero]
  | succ N ih =>
    intro f hf h hb
    obtain ⟨h0, h1⟩ := flat_succ_iff.1 h
    obtain ⟨hb0, hb1⟩ := flat_succ_iff.1 hb
    have hdf := contDiffAt_fderiv hf
    have hh : ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z 1) 0 := hdf.clm_apply contDiffAt_const
    have hh1 : Flat N (fun z => fderiv ℝ f z 1) :=
      flat_clm hdf h1 (ContinuousLinearMap.apply ℝ ℂ (1:ℂ))
    have hh2 : Flat N (dbar (fun z => fderiv ℝ f z 1)) :=
      flat_congr (dbar_partial hf) (flat_clm (contDiffAt_fderiv (contDiffAt_dbar hf)) hb1
        (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)))
    obtain ⟨b, hb2, hb3, -⟩ := ih _ hh hh1 hh2
    have hdb := isBigO_of_flat (N+1) (contDiffAt_dbar hf) hb
    have ht : ∀ z, fderiv ℝ f z Complex.I
        = Complex.I * fderiv ℝ f z 1 - Complex.I * dbar f z := by
      intro z; unfold dbar; linear_combination (fderiv ℝ f z Complex.I) * Complex.I_sq
    have hN : ((N:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hD : (fun z => fderiv ℝ f z - ContinuousLinearMap.mul ℝ ℂ
        (((N+1 : ℕ):ℂ) * (b / ((N:ℂ)+1)) * z ^ N)) =O[𝓝 0] (fun z => ‖z‖ ^ (N+1)) := by
      have e : (fun z => fderiv ℝ f z - ContinuousLinearMap.mul ℝ ℂ
          (((N+1 : ℕ):ℂ) * (b / ((N:ℂ)+1)) * z ^ N)) = fun z =>
          ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM (fderiv ℝ f z 1 - b * z ^ N)
          + ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM
            (Complex.I * (fderiv ℝ f z 1 - b * z ^ N) - Complex.I * dbar f z) := by
        funext z
        rw [clm_eq (fderiv ℝ f z - _)]
        have e1 : ((N+1 : ℕ):ℂ) * (b / ((N:ℂ)+1)) = b := by push_cast; field_simp
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply', e1, mul_one]
        rw [ht z]
        congr 2
        ring
      rw [e]
      refine ((ContinuousLinearMap.isBigO_comp _ _ _).trans hb2).add
        ((ContinuousLinearMap.isBigO_comp _ _ _).trans ?_)
      exact (hb2.const_mul_left _).sub (hdb.const_mul_left _)
    refine ⟨b / ((N:ℂ)+1), ?_, fun ha => ?_, fun n hn => ?_⟩
    · have hd1 : ∀ z, HasFDerivAt (fun z : ℂ => (b / ((N:ℂ)+1)) * z ^ (N+1))
          (ContinuousLinearMap.mul ℝ ℂ (((N+1 : ℕ):ℂ) * (b / ((N:ℂ)+1)) * z ^ N)) z := by
        intro z
        have := (((hasDerivAt_pow (N+1) z).const_mul (b / ((N:ℂ)+1))).hasFDerivAt).restrictScalars ℝ
        refine this.congr_fderiv ?_
        ext x
        simp
        ring
      refine isBigO_of_fderiv ?_ (by simp [h0]) ?_
      · filter_upwards [eventually_diff hf] with z hz using hz.sub (hd1 z).differentiableAt
      · refine hD.congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_diff hf] with z hz
        exact ((hz.hasFDerivAt.sub (hd1 z)).fderiv).symm
    · have hb00 : b = 0 := by
        rcases div_eq_zero_iff.1 ha with h | h
        · exact h
        · exact absurd h hN
      refine flat_succ_iff.2 ⟨h0, ?_⟩
      have f1 := hb3 hb00
      intro k hk
      have e : fderiv ℝ f = fun z =>
          (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM +
            (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).comp
              (ContinuousLinearMap.mul ℝ ℂ Complex.I)) (fderiv ℝ f z 1)
          - ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).comp
              (ContinuousLinearMap.mul ℝ ℂ Complex.I)) (dbar f z) := by
        funext z
        conv_lhs => rw [clm_eq (fderiv ℝ f z), ht z]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mul_apply', map_sub]
        abel
      have g1 := flat_clm hh f1 (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM +
            (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).comp
              (ContinuousLinearMap.mul ℝ ℂ Complex.I)) k hk
      have g2 := flat_clm (contDiffAt_dbar hf) hb ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ
          Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)) k hk
      rw [e]
      have hk' : (k:ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k) (x := (0:ℂ))
        ((ContinuousLinearMap.contDiff (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM +
            (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).comp
              (ContinuousLinearMap.mul ℝ ℂ Complex.I))).contDiffAt.comp (0:ℂ) (hh.of_le hk'))
        ((ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ
          Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ Complex.I))).contDiffAt.comp (0:ℂ)
          ((contDiffAt_dbar hf).of_le hk'))
      refine Eq.trans this ?_
      change iteratedFDeriv ℝ k (fun z => _) 0 - iteratedFDeriv ℝ k (fun z => _) 0 = 0
      erw [g1, g2, sub_zero]
    · obtain rfl : n = N := by omega
      exact hD

end InjLim
end


section
namespace InjLim
open Metric Filter Topology FiniteEnergyPlane
open scoped ContDiff

open Classical in
private noncomputable def DQ (g : ℂ → ℂ) (z w : ℂ) : ℂ :=
  if w = z then fderiv ℝ g z 1 else (g z - g w) / (z - w)

open Classical in
private noncomputable def ex (f : ℂ → ℂ) (z w : ℂ) : ℕ := mult f w - if w = z then 1 else 0

open Classical in
private noncomputable def QQ (R1 : ℝ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : (roots R1 f (f z)).Finite then ∏ w ∈ h.toFinset, DQ g z w ^ ex f z w else 0

private lemma pow_close {x d : ℂ} {η : ℝ} (hη : 0 ≤ η) (h : ‖x - d‖ ≤ η) (n : ℕ) :
    ‖x ^ n - d ^ n‖ ≤ (‖d‖ + η) ^ n - ‖d‖ ^ n := by
  have hx : ‖x‖ ≤ ‖d‖ + η := by linarith [norm_le_norm_add_norm_sub' x d]
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n+1) - d ^ (n+1) = (x ^ n - d ^ n) * x + d ^ n * (x - d) := by ring
    rw [e]
    calc _ ≤ ‖x ^ n - d ^ n‖ * ‖x‖ + ‖d‖ ^ n * ‖x - d‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ((‖d‖ + η) ^ n - ‖d‖ ^ n) * (‖d‖ + η) + ‖d‖ ^ n * η := by
          have := (norm_nonneg _).trans ih
          gcongr
      _ = _ := by ring

private lemma prod_close (S : Finset ℂ) (D : ℂ → ℂ) (e : ℂ → ℕ) {d : ℂ} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ w ∈ S, e w ≠ 0 → ‖D w - d‖ ≤ η) :
    ‖∏ w ∈ S, D w ^ e w - d ^ ∑ w ∈ S, e w‖ ≤ (‖d‖ + η) ^ (∑ w ∈ S, e w) - ‖d‖ ^ (∑ w ∈ S, e w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    set n := ∑ w ∈ S, e w
    set P := ∏ w ∈ S, D w ^ e w
    have h1 : ‖D a ^ e a - d ^ e a‖ ≤ (‖d‖ + η) ^ e a - ‖d‖ ^ e a := by
      by_cases h0 : e a = 0
      · simp [h0]
      · exact pow_close hη (h a (Finset.mem_insert_self _ _) h0) _
    have hP : ‖P‖ ≤ (‖d‖ + η) ^ n := by
      have := norm_le_norm_add_norm_sub' P (d ^ n)
      rw [norm_pow] at this
      linarith
    have e1 : D a ^ e a * P - d ^ (e a + n) = (D a ^ e a - d ^ e a) * P + d ^ e a * (P - d ^ n) := by
      ring
    rw [e1]
    calc _ ≤ ‖D a ^ e a - d ^ e a‖ * ‖P‖ + ‖d‖ ^ e a * ‖P - d ^ n‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ((‖d‖ + η) ^ e a - ‖d‖ ^ e a) * (‖d‖ + η) ^ n + ‖d‖ ^ e a * ((‖d‖ + η) ^ n - ‖d‖ ^ n) := by
          have := (norm_nonneg _).trans h1
          gcongr
      _ = _ := by ring

private lemma cpt_ev {ι : Type*} {l : Filter ι} {K : Set ℂ} (hK : IsCompact K) {P : ι → ℂ → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 x, P p.1 p.2) : ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ x ∈ s, P i x) (by simp)
    (fun s t hst ht => ht.mono fun i hi x hx => hi x (hst hx))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)) fun x hx => ?_
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h x hx)
  exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, hp.mono fun i hi y hy => hpq hi hy⟩

private lemma ev_ball {ι : Type*} {l : Filter ι} {w₀ : ℂ} {P : ι → ℂ → Prop}
    (h : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 w₀, P p.1 p.2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ w ∈ ball w₀ s, P i w := by
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 hq
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  filter_upwards [hp] with i hi w hw
  exact hpq hi (H w (ball_subset_ball hs.2.le hw))

private lemma prod_cont (Z : Finset ℂ) (q : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℂ → ℂ, (∀ w ∈ Z, ‖x w - q w‖ < δ) → ‖∏ w ∈ Z, x w - ∏ w ∈ Z, q w‖ < ε := by
  have hc : Continuous fun y : Z → ℂ => ∏ w : Z, y w := by fun_prop
  obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 hc (fun w => q w) ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := H (fun w => x w) ((dist_pi_lt_iff hδ).2 fun w => by
    rw [dist_eq_norm]; exact hx w w.2)
  rw [dist_eq_norm] at this
  rwa [Finset.prod_coe_sort Z x, Finset.prod_coe_sort Z q] at this

private lemma sph_le {R1 : ℝ} : ∀ x ∈ sphere (0:ℂ) R1, ‖x‖ ≤ R1 := fun x hx => by
  have : ‖x‖ = R1 := by simpa using hx
  exact this.le

/-- the data of a convergent family -/
private structure Fam {ι : Type*} (l : Filter ι) (R R1 : ℝ) (F G : ι → ℂ → ℂ) (μs : ι → ℂ → ℂ →L[ℝ] ℂ)
    (f g : ℂ → ℂ) (μ : ℂ → ℂ →L[ℝ] ℂ) : Prop where
  hR : R1 < R
  hB : ∀ᶠ i in l, Belt R (F i) (μs i)
  hb : Belt R f μ
  hG : ∀ᶠ i in l, DifferentiableOn ℝ (G i) (ball 0 R)
  cF : ∀ x : ℂ, ‖x‖ ≤ R1 → Tendsto (fun p : ι × ℂ => F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))
  cG : ∀ x : ℂ, ‖x‖ ≤ R1 → Tendsto (fun p : ι × ℂ => G p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))
  cG' : ∀ x : ℂ, ‖x‖ ≤ R1 →
    Tendsto (fun p : ι × ℂ => fderiv ℝ (G p.1) p.2) (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x))
  hlin : ∀ x : ℂ, ‖x‖ < R1 → fderiv ℝ f x = 0 → fderiv ℝ g x Complex.I = Complex.I * fderiv ℝ g x 1

/-- constant families -/
private lemma Fam.const {ι : Type*} (l : Filter ι) {R R1 : ℝ} {f g : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ}
    (hR : R1 < R) (hb : Belt R f μ) (hg : ContDiffOn ℝ 1 g (ball 0 R))
    (hlin : ∀ x : ℂ, ‖x‖ < R1 → fderiv ℝ f x = 0 →
      fderiv ℝ g x Complex.I = Complex.I * fderiv ℝ g x 1) :
    Fam l R R1 (fun _ => f) (fun _ => g) (fun _ => μ) f g μ where
  hR := hR
  hB := Eventually.of_forall fun _ => hb
  hb := hb
  hG := Eventually.of_forall fun _ => hg.differentiableOn (by simp)
  cF y hy := (hb.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds
    (by simpa using hy.trans_lt hR))).tendsto.comp tendsto_snd
  cG y hy := (hg.continuousOn.continuousAt (isOpen_ball.mem_nhds
    (by simpa using hy.trans_lt hR))).tendsto.comp tendsto_snd
  cG' y hy := ((hg.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
    (isOpen_ball.mem_nhds (by simpa using hy.trans_lt hR))).tendsto.comp tendsto_snd
  hlin := hlin

section
variable {ι : Type*} {l : Filter ι} {R R1 : ℝ} {F G : ι → ℂ → ℂ} {μs : ι → ℂ → ℂ →L[ℝ] ℂ}
  {f g : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ}

private lemma Fam.root_ne (H : Fam l R R1 F G μs f g μ) {z : ι → ℂ} {zs : ℂ} (hz : Tendsto z l (𝓝 zs))
    (hzs : ‖zs‖ < R1) {K : Set ℂ} (hK : IsCompact K) (hKs : ∀ x ∈ K, ‖x‖ ≤ R1)
    (hne : ∀ x ∈ K, f x ≠ f zs) : ∀ᶠ i in l, ∀ w ∈ K, F i w ≠ F i (z i) := by
  have hc : Tendsto (fun i => F i (z i)) l (𝓝 (f zs)) :=
    (H.cF zs hzs.le).comp (tendsto_id.prodMk hz)
  refine cpt_ev hK fun x hx => ?_
  have h1 := (H.cF x (hKs x hx)).sub (hc.comp tendsto_fst)
  filter_upwards [h1.eventually_ne (sub_ne_zero.2 (hne x hx))] with p hp h0
  exact hp (sub_eq_zero.2 h0)

private lemma Fam.degree (H : Fam l R R1 F G μs f g μ) {z : ι → ℂ} {zs : ℂ} (hz : Tendsto z l (𝓝 zs))
    (hzs : ‖zs‖ < R1) (hne : ∀ w, ‖w‖ = R1 → f w ≠ f zs) {w₀ : ℂ} (hw₀ : w₀ ∈ roots R1 f (f zs)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ Z : Finset ℂ,
      (∀ w, w ∈ Z ↔ w ∈ roots R1 (F i) (F i (z i)) ∧ w ∈ ball w₀ s) →
        ∑ w ∈ Z, mult (F i) w = mult f w₀ := by
  obtain ⟨hm1, ⟨r, hr, hw⟩, -⟩ := H.hb.mult_spec H.hR hw₀ hne
  have hiso := (H.hb.local_zero H.hR hw₀.1 hw₀.2 hne).1
  rw [eventually_nhdsWithin_iff] at hiso
  have hin : ∀ᶠ w in 𝓝 w₀, w ∈ ball (0:ℂ) R1 := isOpen_ball.mem_nhds (by simpa using hw₀.1)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 (hiso.and hin)
  have hc : Tendsto (fun i => F i (z i)) l (𝓝 (f zs)) :=
    (H.cF zs hzs.le).comp (tendsto_id.prodMk hz)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hε)] with s hs
  have hs0 : 0 < s := hs.1
  have hsr : s < r := hs.2.trans_le (min_le_left _ _)
  have hsε : s < ε := hs.2.trans_le (min_le_right _ _)
  have hsub : closedBall w₀ s ⊆ ball 0 R1 := fun w hw => (hεs w (closedBall_subset_ball hsε hw)).2
  have hsph : ∀ w ∈ sphere w₀ s, f w ≠ f zs := fun w hw => (hεs w (closedBall_subset_ball hsε
    (sphere_subset_closedBall hw))).1 (by
      rintro (rfl : w = w₀)
      simp at hw; exact hs0.ne hw)
  have hcl : ∀ᶠ i in l, ∀ w ∈ sphere w₀ s,
      ‖(F i w - F i (z i)) - (f w - f zs)‖ < ‖f w - f zs‖ := by
    refine cpt_ev (isCompact_sphere _ _) fun x hx => ?_
    have hx1 : ‖x‖ < R1 := by simpa using hsub (sphere_subset_closedBall hx)
    have hfc : Tendsto (fun p : ι × ℂ => f p.2 - f zs) (l ×ˢ 𝓝 x) (𝓝 (f x - f zs)) :=
      ((H.hb.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (by simpa using hx1.trans H.hR))).tendsto.comp tendsto_snd).sub_const _
    have h1 := (((H.cF x hx1.le).sub (hc.comp tendsto_fst)).sub hfc).norm
    rw [sub_self, norm_zero] at h1
    exact h1.eventually_lt hfc.norm (norm_pos_iff.2 (sub_ne_zero.2 (hsph x hx)))
  have hR1 := H.root_ne hz hzs (isCompact_sphere (0:ℂ) R1) sph_le (by simpa using hne)
  filter_upwards [hcl, hR1, H.hB] with i h1 h2 h3 Z hZ
  have hmem : ∀ t, w₀ + ccwLoop s t ∈ sphere w₀ s := fun t => by simp [norm_ccwLoop hs0.le]
  have hsub' : closedBall w₀ s ⊆ ball 0 R := hsub.trans (ball_subset_ball H.hR.le)
  refine h3.sum_mult H.hR (by simpa using h2) hs0 hsub (fun w hw h0 => ?_) (k := mult f w₀) ?_ Z hZ
  · have := h1 w hw
    rw [h0, sub_self, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  · refine wind_leash (hw s ⟨hs0, hsr⟩) ?_ ?_ fun t => h1 _ (hmem t)
    · refine Continuous.sub ?_ continuous_const
      exact h3.smooth.continuousOn.comp_continuous (continuous_const.add (continuous_ccwLoop s))
        fun t => hsub' (sphere_subset_closedBall (hmem t))
    · intro t; simp only [periodic_ccwLoop s t]

private lemma Fam.close (H : Fam l R R1 F G μs f g μ) {z : ι → ℂ} {zs : ℂ} (hz : Tendsto z l (𝓝 zs))
    (hzs : ‖zs‖ < R1) {w₀ : ℂ} (hw₀ : ‖w₀‖ < R1) (hd : w₀ = zs → fderiv ℝ f zs = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ w ∈ ball w₀ s, ‖DQ (G i) (z i) w - DQ g zs w₀‖ ≤ η := by
  by_cases h0 : w₀ = zs
  · subst h0
    set L := fderiv ℝ g w₀ with hL
    have hlin : ∀ x, L x = L 1 * x := by
      intro x
      have : x = x.re • (1:ℂ) + x.im • Complex.I := by simp [Complex.re_add_im]
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, H.hlin w₀ hw₀ (hd rfl)]
      conv_rhs => rw [← Complex.re_add_im x]
      simp only [Complex.real_smul, hL]; ring
    have h1 : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 w₀, ‖fderiv ℝ (G p.1) p.2 - L‖ ≤ η := by
      have := ((H.cG' w₀ hw₀.le).sub_const L).norm
      rw [sub_self, norm_zero] at this
      exact (this.eventually_lt_const hη).mono fun _ h => h.le
    have hin : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 w₀, p.2 ∈ ball (0:ℂ) R :=
      tendsto_snd.eventually (isOpen_ball.mem_nhds (by simpa using hw₀.trans H.hR))
    filter_upwards [ev_ball (P := fun i w => ‖fderiv ℝ (G i) w - L‖ ≤ η) h1, ev_ball (P := fun _ w => w ∈ ball (0:ℂ) R) hin, self_mem_nhdsWithin] with s h2 h3 h4
    filter_upwards [h2, h3, H.hG, hz.eventually (ball_mem_nhds w₀ h4)] with i a1 a2 a3 a4 w hw
    have hD : DQ g w₀ w₀ = L 1 := by simp [DQ, hL]
    rw [hD]
    unfold DQ
    split_ifs with h5
    · have := (fderiv ℝ (G i) (z i) - L).le_opNorm 1
      rw [norm_one, mul_one] at this
      exact this.trans (a1 _ a4)
    · have hne : z i - w ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
      have hmv := (convex_ball w₀ s).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := G i) (φ := L)
        (fun x hx => a3.differentiableAt (isOpen_ball.mem_nhds (a2 x hx))) a1 hw a4
      rw [hlin] at hmv
      have e : (G i (z i) - G i w) / (z i - w) - L 1
        = (G i (z i) - G i w - L 1 * (z i - w)) / (z i - w) := by field_simp
      rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
      exact hmv
  · have h1 : Tendsto (fun p : ι × ℂ => (G p.1 (z p.1) - G p.1 p.2) / (z p.1 - p.2)) (l ×ˢ 𝓝 w₀)
        (𝓝 ((g zs - g w₀) / (zs - w₀))) := by
      have hc : Tendsto (fun i => G i (z i)) l (𝓝 (g zs)) :=
        (H.cG zs hzs.le).comp (tendsto_id.prodMk hz)
      exact ((hc.comp tendsto_fst).sub (H.cG w₀ hw₀.le)).div
        ((hz.comp tendsto_fst).sub tendsto_snd) (sub_ne_zero.2 (Ne.symm h0))
    have h2 : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 w₀, p.2 ≠ z p.1 := by
      have := ((tendsto_snd (f := l) (g := 𝓝 w₀)).sub (hz.comp tendsto_fst)).eventually_ne
        (sub_ne_zero.2 h0)
      exact this.mono fun p hp h => hp (sub_eq_zero.2 h)
    have h3 := (h1.sub_const ((g zs - g w₀) / (zs - w₀))).norm
    rw [sub_self, norm_zero] at h3
    refine ev_ball (P := fun i w => ‖DQ (G i) (z i) w - DQ g zs w₀‖ ≤ η) ?_
    filter_upwards [h2, h3.eventually_lt_const hη] with p a1 a2
    unfold DQ
    rw [if_neg a1, if_neg h0]
    exact a2.le

open Classical in
private lemma Fam.partial_tendsto (H : Fam l R R1 F G μs f g μ) {z : ι → ℂ} {zs : ℂ}
    (hz : Tendsto z l (𝓝 zs)) (hzs : ‖zs‖ < R1) (hne : ∀ w, ‖w‖ = R1 → f w ≠ f zs) {w₀ : ℂ}
    (hw₀ : w₀ ∈ roots R1 f (f zs)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ Z : Finset ℂ,
      (∀ w, w ∈ Z ↔ w ∈ roots R1 (F i) (F i (z i)) ∧ w ∈ ball w₀ s) →
        ‖∏ w ∈ Z, DQ (G i) (z i) w ^ ex (F i) (z i) w - DQ g zs w₀ ^ ex f zs w₀‖ < ε := by
  set d := DQ g zs w₀
  set n := ex f zs w₀ with hn
  obtain ⟨η, hη, hηε⟩ : ∃ η > (0:ℝ), (‖d‖ + η) ^ n - ‖d‖ ^ n < ε := by
    have hc : Tendsto (fun η : ℝ => (‖d‖ + η) ^ n - ‖d‖ ^ n) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => (‖d‖ + η) ^ n - ‖d‖ ^ n := by fun_prop
      have := this.tendsto 0
      simp only [add_zero, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨η, h1, h2⟩ := ((hc.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  obtain ⟨hm1, -, hm3⟩ := H.hb.mult_spec H.hR hw₀ hne
  have hR1 := H.root_ne hz hzs (isCompact_sphere (0:ℂ) R1) sph_le (by simpa using hne)
  -- the exponent sum
  have hsum : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ i in l, ∀ Z : Finset ℂ,
      (∀ w, w ∈ Z ↔ w ∈ roots R1 (F i) (F i (z i)) ∧ w ∈ ball w₀ s) →
        ∑ w ∈ Z, ex (F i) (z i) w = n := by
    by_cases h0 : w₀ = zs
    · filter_upwards [H.degree hz hzs hne hw₀, self_mem_nhdsWithin] with s h1 h2
      have hzi : ∀ᶠ i in l, ‖z i‖ < R1 := (hz.norm).eventually_lt_const hzs
      filter_upwards [h1, hz.eventually (ball_mem_nhds zs h2), hzi, H.hB, hR1]
        with i a1 a2 a3 a4 a5 Z hZ
      have hzZ : z i ∈ Z := (hZ _).2 ⟨⟨a3, rfl⟩, by rw [h0]; exact a2⟩
      have e1 : ∑ w ∈ Z, (ex (F i) (z i) w + if w = z i then 1 else 0) = ∑ w ∈ Z, mult (F i) w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have := (a4.mult_spec H.hR ((hZ w).1 hw).1 (by simpa using a5)).1
        unfold ex
        split_ifs <;> omega
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Z (z i), if_pos hzZ, a1 Z hZ] at e1
      rw [hn, ex, if_pos h0]; omega
    · have h3 : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 w₀, p.2 ≠ z p.1 := by
        have := ((tendsto_snd (f := l) (g := 𝓝 w₀)).sub (hz.comp tendsto_fst)).eventually_ne
          (sub_ne_zero.2 h0)
        exact this.mono fun p hp h => hp (sub_eq_zero.2 h)
      filter_upwards [H.degree hz hzs hne hw₀, ev_ball (P := fun i w => w ≠ z i) h3] with s h1 h2
      filter_upwards [h1, h2] with i a1 a2 Z hZ
      rw [hn, ex, if_neg h0, tsub_zero, ← a1 Z hZ]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [ex, if_neg (a2 w ((hZ w).1 hw).2), tsub_zero]
  by_cases hcase : w₀ = zs ∧ fderiv ℝ f zs ≠ 0
  · have hn0 : n = 0 := by
      have : mult f w₀ = 1 := hm3 (by rw [hcase.1]; exact hcase.2)
      rw [hn, ex, if_pos hcase.1, this]
    filter_upwards [hsum] with s h1
    filter_upwards [h1] with i a1 Z hZ
    have h2 := a1 Z hZ
    rw [hn0] at h2 ⊢
    rw [Finset.prod_eq_one fun w hw => by rw [(Finset.sum_eq_zero_iff.1 h2) w hw, pow_zero]]
    simpa using hε
  · have hcl := H.close hz hzs hw₀.1 (fun h => by
      by_contra h'; exact hcase ⟨h, h'⟩) hη
    filter_upwards [hsum, hcl] with s h1 h2
    filter_upwards [h1, h2] with i a1 a2 Z hZ
    have := prod_close Z (DQ (G i) (z i)) (ex (F i) (z i)) hη.le
      (fun w hw _ => a2 w ((hZ w).1 hw).2)
    rw [a1 Z hZ] at this
    exact this.trans_lt hηε

private lemma Fam.tendsto_QQ (H : Fam l R R1 F G μs f g μ) {z : ι → ℂ} {zs : ℂ}
    (hz : Tendsto z l (𝓝 zs)) (hzs : ‖zs‖ < R1) (hne : ∀ w, ‖w‖ = R1 → f w ≠ f zs) :
    Tendsto (fun i => QQ R1 (F i) (G i) (z i)) l (𝓝 (QQ R1 f g zs)) := by
  classical
  have hfin := H.hb.finite_roots H.hR hne
  set Z₀ := hfin.toFinset with hZ₀
  have hmem : ∀ w, w ∈ Z₀ ↔ w ∈ roots R1 f (f zs) := fun w => by simp [hZ₀]
  have hQ : QQ R1 f g zs = ∏ w ∈ Z₀, DQ g zs w ^ ex f zs w := by rw [QQ, dif_pos hfin]
  rw [hQ, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hprod⟩ := prod_cont Z₀ (fun w => DQ g zs w ^ ex f zs w) hε
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w₀ ∈ Z₀, ∀ᶠ i in l, ∀ Z : Finset ℂ,
      (∀ w, w ∈ Z ↔ w ∈ roots R1 (F i) (F i (z i)) ∧ w ∈ ball w₀ s) →
        ‖∏ w ∈ Z, DQ (G i) (z i) w ^ ex (F i) (z i) w - DQ g zs w₀ ^ ex f zs w₀‖ < δ :=
    (Filter.eventually_all_finset Z₀).2 fun w₀ hw₀ => H.partial_tendsto hz hzs hne ((hmem _).1 hw₀) hδ
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a ∈ Z₀, ∀ b ∈ Z₀, a ≠ b → 2 * s < dist a b := by
    refine (Filter.eventually_all_finset Z₀).2 fun a _ => (Filter.eventually_all_finset Z₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun s h => absurd hab h
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hab))] with s hs _
      linarith [hs.2]
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  replace hs0 : 0 < s := hs0
  have hK : IsCompact (closedBall (0:ℂ) R1 \ ⋃ w ∈ Z₀, ball w s) :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  have h3 := H.root_ne hz hzs hK (fun x hx => by simpa using hx.1) (fun x hx h0 => by
    have hx1 : ‖x‖ ≤ R1 := by simpa using hx.1
    have : x ∈ Z₀ := (hmem x).2 ⟨lt_of_le_of_ne hx1 fun h => hne x h h0, h0⟩
    exact hx.2 (Set.mem_biUnion this (mem_ball_self hs0)))
  have hR1 := H.root_ne hz hzs (isCompact_sphere (0:ℂ) R1) sph_le (by simpa using hne)
  filter_upwards [(Filter.eventually_all_finset Z₀).2 hs1, h3, H.hB, hR1] with i a1 a2 a3 a4
  have hfi := a3.finite_roots H.hR (c := F i (z i)) (by simpa using a4)
  set Zi := hfi.toFinset with hZi
  have hmi : ∀ w, w ∈ Zi ↔ w ∈ roots R1 (F i) (F i (z i)) := fun w => by simp [hZi]
  have hQi : QQ R1 (F i) (G i) (z i) = ∏ w ∈ Zi, DQ (G i) (z i) w ^ ex (F i) (z i) w := by
    rw [QQ, dif_pos hfi]
  have hU : Zi = Z₀.biUnion fun w₀ => Zi.filter (· ∈ ball w₀ s) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun hw => ?_, fun ⟨_, _, h, _⟩ => h⟩
    by_contra hcon
    push Not at hcon
    have hwr := (hmi w).1 hw
    refine a2 w ⟨by simpa using hwr.1.le, ?_⟩ hwr.2
    simp only [Set.mem_iUnion, not_exists]
    exact fun w₀ hw₀ h => hcon w₀ hw₀ hw h
  rw [hQi, hU, Finset.prod_biUnion, dist_eq_norm]
  · refine hprod (fun w₀ => ∏ w ∈ Zi.filter (· ∈ ball w₀ s), DQ (G i) (z i) w ^ ex (F i) (z i) w)
      fun w₀ hw₀ => a1 w₀ hw₀ _ fun w => ?_
    rw [Finset.mem_filter, hmi]
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    have h5 := mem_ball.1 (Finset.mem_filter.1 hw).2
    have h6 := mem_ball.1 (Finset.mem_filter.1 hw').2
    have := hs2 a ha b hb hab
    have := dist_triangle_left a b w
    linarith

end

/-- uniform separation of the boundary -/
private lemma Fam.sep {R R1 ρ : ℝ} {F G : ℕ → ℂ → ℂ} {μs : ℕ → ℂ → ℂ →L[ℝ] ℂ}
    {f g : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (H : Fam atTop R R1 F G μs f g μ) (hρ : ρ < R1)
    (hne : ∀ z w, ‖z‖ ≤ ρ → ‖w‖ = R1 → f w ≠ f z) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0:ℂ) ρ, ∀ w ∈ sphere (0:ℂ) R1, F n w ≠ F n z := by
  refine cpt_ev (isCompact_closedBall _ _) (P := fun n z => ∀ w ∈ sphere (0:ℂ) R1, F n w ≠ F n z)
    fun x hx => ?_
  have hx' : ‖x‖ ≤ ρ := by simpa using hx
  refine cpt_ev (isCompact_sphere _ _) (P := fun (p : ℕ × ℂ) w => F p.1 w ≠ F p.1 p.2) fun w hw' => ?_
  have hw'' : ‖w‖ = R1 := by simpa using hw'
  have t1 : Tendsto (fun q : (ℕ × ℂ) × ℂ => F q.1.1 q.2) ((atTop ×ˢ 𝓝 x) ×ˢ 𝓝 w) (𝓝 (f w)) :=
    (H.cF w hw''.le).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)
  have t2 : Tendsto (fun q : (ℕ × ℂ) × ℂ => F q.1.1 q.1.2) ((atTop ×ˢ 𝓝 x) ×ˢ 𝓝 w) (𝓝 (f x)) :=
    (H.cF x (hx'.trans hρ.le)).comp tendsto_fst
  filter_upwards [(t1.sub t2).eventually_ne (sub_ne_zero.2 (hne x w hx' hw''))] with q hq h0
  exact hq (sub_eq_zero.2 h0)

/-- The topological contradiction. -/
private theorem no_wind {R R1 ρ : ℝ} {F G : ℕ → ℂ → ℂ} {μs : ℕ → ℂ → ℂ →L[ℝ] ℂ}
    {f g : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (H : Fam atTop R R1 F G μs f g μ) (hρ0 : 0 < ρ) (hρ : ρ < R1)
    (hne : ∀ z w, ‖z‖ ≤ ρ → ‖w‖ = R1 → f w ≠ f z)
    (hg : ContDiffOn ℝ 1 g (ball 0 R))
    (hself : ∀ᶠ n in atTop, Belt R (F n) (μs n) ∧ ContDiffOn ℝ 1 (G n) (ball 0 R) ∧
      ∀ x : ℂ, ‖x‖ < R1 → fderiv ℝ (F n) x = 0 →
        fderiv ℝ (G n) x Complex.I = Complex.I * fderiv ℝ (G n) x 1)
    (hQ : ∀ᶠ n in atTop, ∀ z, ‖z‖ ≤ ρ → QQ R1 (F n) (G n) z ≠ 0)
    (hQ0 : ∀ z, ‖z‖ = ρ → QQ R1 f g z ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (hw : HasLoopWind (fun t => QQ R1 f g (0 + ccwLoop ρ t)) k) : False := by
  have hsep := H.sep hρ hne
  -- joint convergence of Q
  have hj : ∀ x : ℂ, ‖x‖ ≤ ρ → Tendsto (fun p : ℕ × ℂ => QQ R1 (F p.1) (G p.1) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (QQ R1 f g x)) := by
    intro x hx
    have H' : Fam (atTop ×ˢ 𝓝 x) R R1 (fun p : ℕ × ℂ => F p.1) (fun p => G p.1) (fun p => μs p.1) f g μ :=
      { hR := H.hR, hb := H.hb, hlin := H.hlin
        hB := tendsto_fst.eventually H.hB
        hG := tendsto_fst.eventually H.hG
        cF := fun y hy => (H.cF y hy).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)
        cG := fun y hy => (H.cG y hy).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)
        cG' := fun y hy => (H.cG' y hy).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd) }
    exact H'.tendsto_QQ tendsto_snd (hx.trans_lt hρ) fun w hw => hne x w hx hw
  have hcQ : ∀ x : ℂ, ‖x‖ = ρ → ContinuousAt (QQ R1 f g) x := by
    intro x hx
    have H' := Fam.const (𝓝 x) H.hR H.hb hg H.hlin
    exact H'.tendsto_QQ tendsto_id (hx.le.trans_lt hρ) fun w hw => hne x w hx.le hw
  have hcl : ∀ᶠ n in atTop, ∀ x ∈ sphere (0:ℂ) ρ,
      ‖QQ R1 (F n) (G n) x - QQ R1 f g x‖ < ‖QQ R1 f g x‖ := by
    refine cpt_ev (isCompact_sphere _ _) fun x hx => ?_
    have hx' : ‖x‖ = ρ := by simpa using hx
    have hc := (hcQ x hx').tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x))
    have h1 := ((hj x hx'.le).sub hc).norm
    rw [sub_self, norm_zero] at h1
    exact h1.eventually_lt hc.norm (norm_pos_iff.2 (hQ0 x hx'))
  obtain ⟨n, h1, h2, h3, h4⟩ := (hsep.and (hself.and (hQ.and hcl))).exists
  have hcont : ContinuousOn (QQ R1 (F n) (G n)) (closedBall 0 ρ) := by
    intro x hx
    have hx' : ‖x‖ ≤ ρ := by simpa using hx
    have H' := Fam.const (𝓝 x) H.hR h2.1 h2.2.1 h2.2.2
    have hca : ContinuousAt (QQ R1 (F n) (G n)) x := H'.tendsto_QQ tendsto_id (hx'.trans_lt hρ)
      fun w hw => h1 x hx w (by simpa using hw)
    exact hca.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := exists_eq_zero_of_hasLoopWind_of_norm_sub_lt (QQ R1 (F n) (G n)) (QQ R1 f g) 0 ρ
    hρ0 hcont k hk hw fun t => h4 _ (by simp [norm_ccwLoop hρ0.le])
  exact h3 x (by simpa using hx) hx0

end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics
open scoped ContDiff NNReal

/-- asymptotic data `f = a z^(n+1) + O(|z|^(n+2))`, with derivatives -/
private structure Asy (f : ℂ → ℂ) (a : ℂ) (n : ℕ) : Prop where
  ha : a ≠ 0
  h0 : (fun z => f z - a * z ^ (n+1)) =O[𝓝 0] (fun z => ‖z‖ ^ (n+2))
  h1 : (fun z => fderiv ℝ f z - ContinuousLinearMap.mul ℝ ℂ (((n+1 : ℕ):ℂ) * a * z ^ n))
        =O[𝓝 0] (fun z => ‖z‖ ^ (n+1))

private lemma tendsto_div_of_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {h : ℂ → F} {n : ℕ} (hh : h =O[𝓝 0] fun z => ‖z‖ ^ (n+1)) (c : ℂ) :
    Tendsto (fun z => (c * z ^ n)⁻¹ • h z) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hh.bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ => ‖c‖⁻¹ * C * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun z : ℂ => ‖c‖⁻¹ * C * ‖z‖ := by fun_prop
    have := this.tendsto 0
    simp only [norm_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
  have hz0' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [norm_smul, norm_inv, norm_mul, norm_pow, mul_inv]
  rw [norm_pow, norm_norm] at hz
  calc _ ≤ ‖c‖⁻¹ * (‖z‖ ^ n)⁻¹ * (C * ‖z‖ ^ (n+1)) := by gcongr
    _ = ‖c‖⁻¹ * C * ‖z‖ * ((‖z‖ ^ n)⁻¹ * ‖z‖ ^ n) := by ring
    _ = ‖c‖⁻¹ * C * ‖z‖ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hz0'.ne'), mul_one]

/-- N-th root coordinate -/
private lemma Asy.exists_root {f : ℂ → ℂ} {a : ℂ} {n : ℕ} (H : Asy f a n)
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ f z) (hf0 : f 0 = 0) :
    ∃ r > (0:ℝ), ∃ ψ : ℂ → ℂ, ψ 0 = 0 ∧ (∀ z ∈ ball (0:ℂ) r, a * ψ z ^ (n+1) = f z) ∧
      (∀ z ∈ ball (0:ℂ) r, DifferentiableAt ℝ ψ z ∧
        ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/4) ∧
      Tendsto (fun z => ψ z / z) (𝓝[≠] 0) (𝓝 1) := by
  have ha := H.ha
  set q : ℂ → ℂ := fun z => f z / (a * z ^ (n+1)) with hq
  have hq1 : Tendsto q (𝓝[≠] 0) (𝓝 1) := by
    have := (tendsto_div_of_isBigO H.h0 a).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    simp only [hq, smul_eq_mul]; field_simp; ring
  set ψ : ℂ → ℂ := fun z => z * Complex.exp (Complex.log (q z) / ((n+1 : ℕ):ℂ)) with hψ
  have hN : ((n+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψz : Tendsto (fun z => ψ z / z) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun z => Complex.exp (Complex.log (q z) / ((n+1 : ℕ):ℂ))) (𝓝[≠] 0) (𝓝 1) := by
      have h2 := (hq1.clog (by simp)).div_const ((n+1 : ℕ):ℂ)
      rw [Complex.log_one, zero_div] at h2
      have := (Complex.continuous_exp.tendsto 0).comp h2
      rwa [Complex.exp_zero] at this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    simp only [hψ]; field_simp
  have hslit : ∀ᶠ z in 𝓝[≠] (0:ℂ), q z ∈ Complex.slitPlane :=
    hq1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hpow : ∀ z, z ≠ 0 → q z ≠ 0 → a * ψ z ^ (n+1) = f z := by
    intro z hz hqz
    simp only [hψ, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ hN, Complex.exp_log hqz, hq]
    field_simp
  -- differentiability off zero
  have hdiff : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℝ ψ z := by
    filter_upwards [hslit, hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 h2 h3
    have h3' : z ≠ 0 := h3
    have hqd : DifferentiableAt ℝ q z := by
      have hp : DifferentiableAt ℝ (fun z : ℂ => a * z ^ (n+1)) z :=
        ((differentiableAt_id.pow (n+1)).const_mul a)
      have hi := hp.inv (mul_ne_zero ha (pow_ne_zero (n+1) h3'))
      have := h2.mul hi
      simp only [hq, div_eq_mul_inv]
      exact this
    have h4 : DifferentiableAt ℝ (fun z => Complex.log (q z)) z :=
      ((Complex.differentiableAt_log h1).restrictScalars ℝ).comp z hqd
    have h5 : DifferentiableAt ℝ (fun z => Complex.log (q z) / ((n+1 : ℕ):ℂ)) z := by
      simp only [div_eq_mul_inv]
      exact h4.mul_const _
    have h6 : DifferentiableAt ℝ Complex.exp (Complex.log (q z) / ((n+1 : ℕ):ℂ)) :=
      DifferentiableAt.restrictScalars ℝ (𝕜' := ℂ) (Complex.differentiable_exp _)
    exact differentiableAt_id.mul (h6.comp z h5)
  have hderiv : ∀ᶠ z in 𝓝[≠] (0:ℂ), fderiv ℝ ψ z =
      ((ψ z / z) ^ n)⁻¹ • ((((n+1 : ℕ):ℂ) * a * z ^ n)⁻¹ • fderiv ℝ f z) := by
    have hev : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ᶠ y in 𝓝 z, y ≠ 0 ∧ q y ∈ Complex.slitPlane := by
      have h0 : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
      filter_upwards [eventually_eventually_nhdsWithin.2 (h0.and hslit), h0] with z h hz
      rwa [isOpen_compl_singleton.nhdsWithin_eq hz] at h
    filter_upwards [hdiff, hev, hψz.eventually_ne one_ne_zero, self_mem_nhdsWithin] with z h1 h2 h3 h4
    have h4' : z ≠ 0 := h4
    have hψne : ψ z ≠ 0 := fun h => h3 (by rw [h, zero_div])
    have e1 : (fun y => a * ψ y ^ (n+1)) =ᶠ[𝓝 z] f := h2.mono fun y hy =>
      hpow y hy.1 (Complex.slitPlane_ne_zero hy.2)
    have e2 : HasFDerivAt (fun y => a * ψ y ^ (n+1))
        ((a * (((n+1 : ℕ):ℂ) * ψ z ^ n)) • fderiv ℝ ψ z) z := by
      have hp := ((hasDerivAt_pow (n+1) (ψ z)).const_mul a).hasFDerivAt.restrictScalars ℝ
      refine (hp.comp z h1.hasFDerivAt).congr_fderiv ?_
      ext x
      simp [mul_comm]
    have e3 := (e1.symm.hasFDerivAt_iff.2 e2).fderiv
    rw [e3, smul_smul, smul_smul]
    have : ((ψ z / z) ^ n)⁻¹ * (((n+1 : ℕ):ℂ) * a * z ^ n)⁻¹ * (a * (((n+1 : ℕ):ℂ) * ψ z ^ n)) = 1 := by
      rw [div_pow]; field_simp
    rw [this, one_smul]
  have hlim : Tendsto (fun z => fderiv ℝ ψ z) (𝓝[≠] 0) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) := by
    have h1 := (tendsto_div_of_isBigO H.h1 (((n+1 : ℕ):ℂ) * a)).add_const (ContinuousLinearMap.id ℝ ℂ)
    rw [zero_add] at h1
    have h2 : Tendsto (fun z => ((ψ z / z) ^ n)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
      have := (hψz.pow n).inv₀ (by simp)
      simpa using this
    have h3 := h2.smul h1
    rw [one_smul] at h3
    refine h3.congr' ?_
    filter_upwards [hderiv, self_mem_nhdsWithin] with z h4 h5
    have h5' : z ≠ 0 := h5
    rw [h4]
    congr 1
    rw [smul_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
    ext x
    simp
    field_simp
  have hd0 : HasFDerivAt ψ (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : HasDerivAt ψ 1 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine hψz.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [slope_def_field, hψ0, sub_zero, sub_zero]
    have := h1.hasFDerivAt.restrictScalars ℝ
    refine this.congr_fderiv ?_
    ext x; simp
  have hnear : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/4 := by
    have := (hlim.sub_const (ContinuousLinearMap.id ℝ ℂ)).norm
    rw [sub_self, norm_zero] at this
    exact (this.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).mono fun _ h => h.le
  have hall := hnear.and (hdiff.and hslit)
  rw [eventually_nhdsWithin_iff] at hall
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨r, hr, ψ, hψ0, fun z hz => ?_, fun z hz => ?_, hψz⟩
  · by_cases h0 : z = 0
    · subst h0; rw [hψ0, hf0]; simp
    · exact hpow z h0 (Complex.slitPlane_ne_zero (hrs z hz h0).2.2)
  · by_cases h0 : z = 0
    · subst h0
      refine ⟨hd0.differentiableAt, ?_⟩
      rw [hd0.fderiv, sub_self, norm_zero]; norm_num
    · exact ⟨(hrs z hz h0).2.1, (hrs z hz h0).1⟩

/-- sheet maps -/
private lemma exists_sheets {r : ℝ} (hr : 0 < r) {ψ : ℂ → ℂ} (h0 : ψ 0 = 0)
    (hd : ∀ z ∈ ball (0:ℂ) r, DifferentiableAt ℝ ψ z ∧
        ‖fderiv ℝ ψ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/4) :
    (∀ z ∈ ball (0:ℂ) r, ∀ w ∈ ball (0:ℂ) r, 3/4 * ‖z - w‖ ≤ ‖ψ z - ψ w‖ ∧
      ‖ψ z - ψ w‖ ≤ 5/4 * ‖z - w‖) ∧
    ∃ s > (0:ℝ), s ≤ r ∧ ∀ e : ℂ, ‖e‖ = 1 → ∃ σ : ℂ → ℂ, ∀ z ∈ ball (0:ℂ) s,
      σ z ∈ ball (0:ℂ) r ∧ ψ (σ z) = e * ψ z := by
  have hA : ∀ z ∈ ball (0:ℂ) r, ∀ w ∈ ball (0:ℂ) r, ‖ψ z - ψ w - (z - w)‖ ≤ 1/4 * ‖z - w‖ := by
    intro z hz w hw
    exact (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (φ := ContinuousLinearMap.id ℝ ℂ) (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) hw hz
  refine ⟨fun z hz w hw => ?_, ?_⟩
  · have h1 := hA z hz w hw
    constructor
    · have := norm_sub_norm_le (z - w) (ψ z - ψ w)
      have e := norm_sub_rev (z - w) (ψ z - ψ w)
      rw [e] at this; linarith
    · have := norm_le_norm_add_norm_sub' (ψ z - ψ w) (z - w)
      linarith
  · have hap : ApproximatesLinearOn ψ ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
        (ball 0 r) (1/4 : ℝ≥0) := by
      intro z hz w hw
      simpa using hA z hz w hw
    have hc : Subsingleton ℂ ∨ (1/4 : ℝ≥0) <
        ‖((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
      right
      have : ‖((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
        change ‖ContinuousLinearMap.id ℝ ℂ‖₊ = 1
        simp
      rw [this, inv_one]
      rw [← NNReal.coe_lt_coe]; norm_num
    have hr2 : closedBall (0:ℂ) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
    have ht := hap.closedBall_subset_target hc isOpen_ball (b := 0) (ε := r/2) (by linarith) hr2
    have hN : (‖((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ : ℝ) = 1 := by
      change ((‖ContinuousLinearMap.id ℝ ℂ‖₊ : ℝ≥0) : ℝ) = 1
      simp
    rw [h0, NNReal.coe_inv, hN] at ht
    refine ⟨3/10 * r, by linarith, by linarith, fun e he => ?_⟩
    have key : ∀ z ∈ ball (0:ℂ) (3/10 * r), ∃ w ∈ ball (0:ℂ) r, ψ w = e * ψ z := by
      intro z hz
      have hz1 : ‖z‖ < 3/10 * r := by simpa using hz
      have hzr : z ∈ ball (0:ℂ) r := by simp; linarith
      have h1 := hA z hzr 0 (mem_ball_self hr)
      rw [h0, sub_zero, sub_zero] at h1
      have h2 := norm_le_norm_add_norm_sub' (ψ z) z
      have hmem : e * ψ z ∈ (hap.toOpenPartialHomeomorph ψ (ball 0 r) hc isOpen_ball).target := by
        apply ht
        rw [mem_closedBall_zero_iff, norm_mul, he, one_mul]
        push_cast; norm_num; linarith
      rw [hap.toOpenPartialHomeomorph_target] at hmem
      obtain ⟨w, hw, h3⟩ := hmem
      exact ⟨w, hw, h3⟩
    choose! σ hσ1 hσ2 using key
    exact ⟨σ, fun z hz => ⟨hσ1 z hz, hσ2 z hz⟩⟩

end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics MeasureTheory
open scoped ContDiff NNReal

private structure Pair (R : ℝ) (f g : ℂ → ℂ) (μ ν : ℂ → ℂ →L[ℝ] ℂ) (K : ℝ) : Prop where
  hb : Belt R f μ
  hg : ContDiffOn ℝ ∞ g (ball 0 R)
  heq : ∀ z ∈ ball (0:ℂ) R,
    fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I + ν z (fderiv ℝ f z Complex.I) = 0
  hνμ : ∀ z ∈ ball (0:ℂ) R, ∀ x, ν z (μ z x) = -(Complex.I * ν z x)
  hK : 0 ≤ K
  hμL : ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, f z = f w →
    ∀ x, ‖μ z x - μ w x‖ ≤ K * ‖g z - g w‖ * ‖x‖
  hνL : ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, f z = f w →
    ∀ x, ‖ν z x - ν w x‖ ≤ K * ‖g z - g w‖ * ‖x‖
  inj : ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, f z = f w → g z = g w → z = w

private lemma decomp (L : ℂ →L[ℝ] ℂ) (x : ℂ) : L x = x.re * L 1 + x.im * L Complex.I := by
  have : x = x.re • (1:ℂ) + x.im • Complex.I := by simp [Complex.re_add_im]
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

private lemma Belt.fderiv_I_mul {R : ℝ} {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (x : ℂ) : fderiv ℝ f z (Complex.I * x) = μ z (fderiv ℝ f z x) := by
  have h1 : fderiv ℝ f z 1 = -μ z (fderiv ℝ f z Complex.I) := eq_neg_of_add_eq_zero_left (h.eq z hz)
  have h2 : μ z (fderiv ℝ f z 1) = fderiv ℝ f z Complex.I := by rw [h1, map_neg, h.sq z hz, neg_neg]
  have e : x = x.re • (1:ℂ) + x.im • Complex.I := by simp [Complex.re_add_im]
  have e' : Complex.I * x = (-x.im) • (1:ℂ) + x.re • Complex.I := by
    conv_lhs => rw [← Complex.re_add_im x]
    simp only [Complex.real_smul]; push_cast; linear_combination (x.im : ℂ) * Complex.I_sq
  rw [e']
  conv_rhs => rw [e]
  simp only [map_add, map_smul]
  rw [h2, h1]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- the pointwise estimate -/
private lemma Pair.dbar_sheet {R : ℝ} {f g : ℂ → ℂ} {μ ν : ℂ → ℂ →L[ℝ] ℂ} {K : ℝ} (P : Pair R f g μ ν K)
    {σ : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (hw : σ z ∈ ball (0:ℂ) R)
    (hσ : DifferentiableAt ℝ σ z) (hf : f ∘ σ =ᶠ[𝓝 z] f) {A B G : ℝ} (hB0 : 0 < B)
    (hA : ‖fderiv ℝ f z 1‖ ≤ A) (hB : ∀ x, B * ‖x‖ ≤ ‖fderiv ℝ f (σ z) x‖)
    (hG : ‖fderiv ℝ g (σ z)‖ ≤ G) :
    ‖fderiv ℝ (fun z => g z - g (σ z)) z 1
      + Complex.I * fderiv ℝ (fun z => g z - g (σ z)) z Complex.I‖
      ≤ (K * A + G * (K * A / B)) * ‖g z - g (σ z)‖ := by
  set w := σ z with hwdef
  set S := fderiv ℝ σ z
  have dg : ∀ y ∈ ball (0:ℂ) R, DifferentiableAt ℝ g y := fun y hy =>
    (P.hg.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have df : ∀ y ∈ ball (0:ℂ) R, DifferentiableAt ℝ f y := fun y hy =>
    (P.hb.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hfzw : f z = f w := hf.eq_of_nhds.symm
  have hD : (fderiv ℝ f w).comp S = fderiv ℝ f z := by
    have h1 := (df w hw).hasFDerivAt.comp z hσ.hasFDerivAt
    rw [← h1.fderiv]; exact hf.fderiv_eq
  have hDx : ∀ x, fderiv ℝ f w (S x) = fderiv ℝ f z x := fun x => by rw [← hD]; rfl
  have hd : fderiv ℝ (fun z => g z - g (σ z)) z = fderiv ℝ g z - (fderiv ℝ g w).comp S :=
    ((dg z hz).hasFDerivAt.sub ((dg w hw).hasFDerivAt.comp z hσ.hasFDerivAt)).fderiv
  set d := ‖g z - g w‖
  set E := S Complex.I - Complex.I * S 1 with hE
  set T := fderiv ℝ f z 1 with hT
  have hEf : fderiv ℝ f w E = μ z T - μ w T := by
    rw [hE, map_sub, hDx, P.hb.fderiv_I_mul hw, hDx]
    have := P.hb.fderiv_I_mul hz 1
    rw [mul_one] at this
    rw [this]
  have hEn : ‖E‖ ≤ K * A / B * d := by
    have h1 := hB E
    rw [hEf] at h1
    have h2 := P.hμL z hz w hw hfzw T
    have h3 : B * ‖E‖ ≤ K * d * A := h1.trans (h2.trans (by
      have := P.hK
      have : 0 ≤ d := norm_nonneg _
      gcongr))
    rw [div_mul_eq_mul_div, le_div_iff₀ hB0]
    linarith
  -- the Cauchy–Riemann identity for `g` in every direction
  have cr : ∀ y ∈ ball (0:ℂ) R, ∀ x, fderiv ℝ g y x + Complex.I * fderiv ℝ g y (Complex.I * x)
      = Complex.I * ν y (fderiv ℝ f y x) := by
    intro y hy x
    have h1 := P.heq y hy
    have h2 : fderiv ℝ f y 1 = -μ y (fderiv ℝ f y Complex.I) :=
      eq_neg_of_add_eq_zero_left (P.hb.eq y hy)
    have h3 : ν y (fderiv ℝ f y 1) = Complex.I * ν y (fderiv ℝ f y Complex.I) := by
      rw [h2, map_neg, P.hνμ y hy, neg_neg]
    have hre : (Complex.I * x).re = -x.im := by simp
    have him : (Complex.I * x).im = x.re := by simp
    have h5 := decomp ((ν y).comp (fderiv ℝ f y)) x
    simp only [ContinuousLinearMap.comp_apply] at h5
    rw [decomp (fderiv ℝ g y) x, decomp (fderiv ℝ g y) (Complex.I * x), hre, him, h5, h3]
    push_cast
    linear_combination ((x.re:ℂ) - Complex.I * x.im) * h1
      + ((x.im:ℂ) * fderiv ℝ g y Complex.I - x.re * ν y (fderiv ℝ f y Complex.I)) * Complex.I_sq
  have e : fderiv ℝ (fun z => g z - g (σ z)) z 1
      + Complex.I * fderiv ℝ (fun z => g z - g (σ z)) z Complex.I
      = Complex.I * (ν z T - ν w T) - Complex.I * fderiv ℝ g w E := by
    rw [hd]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    have h1 := cr z hz 1
    have h2 := cr w hw (S 1)
    rw [mul_one] at h1
    rw [hDx] at h2
    rw [hE, map_sub]
    linear_combination h1 - h2
  rw [e]
  have hd0 : 0 ≤ d := norm_nonneg _
  have b1 : ‖ν z T - ν w T‖ ≤ K * d * A := (P.hνL z hz w hw hfzw T).trans (by
    have := P.hK
    gcongr)
  have b2 : ‖fderiv ℝ g w E‖ ≤ G * (K * A / B * d) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := (norm_nonneg _).trans hG
    gcongr
  calc _ ≤ ‖Complex.I * (ν z T - ν w T)‖ + ‖Complex.I * fderiv ℝ g w E‖ := norm_sub_le _ _
    _ ≤ K * d * A + G * (K * A / B * d) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]; exact add_le_add b1 b2
    _ = _ := by ring

/-- normal form from the factorization -/
private lemma order_form {d : ℂ → ℂ} {ε C : ℝ} (hε : 0 < ε) {θ h : ℂ → ℂ} (hθ : ContinuousOn θ (closedBall 0 ε))
    (hθ0 : ∀ z ∈ closedBall (0:ℂ) ε, θ z ≠ 0) (hh : DifferentiableOn ℂ h (ball 0 ε))
    (hd : ∀ z ∈ ball (0:ℂ) ε, d z = θ z * h z) (hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), d z ≠ 0)
    (hC : ∀ᶠ z in 𝓝 (0:ℂ), ‖d z‖ ≤ C * ‖z‖ ^ 2) :
    ∃ m : ℕ, ∃ κ : ℂ → ℂ, ∃ κ₀ : ℂ, κ₀ ≠ 0 ∧ Tendsto κ (𝓝[≠] 0) (𝓝 κ₀) ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), d z = z ^ (m+2) * κ z := by
  have hb : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) ε := ball_mem_nhds _ hε
  have han : AnalyticAt ℂ h 0 := hh.analyticAt (ball_mem_nhds _ hε)
  have hnz : ¬ ∀ᶠ z in 𝓝 (0:ℂ), h z = 0 := by
    intro h0
    obtain ⟨z, h1, h2, h3⟩ := (hne.and ((h0.and hb).filter_mono nhdsWithin_le_nhds)).exists
    exact h1 (by rw [hd z h3, h2, mul_zero])
  obtain ⟨m, k, hk, hk0, hhk⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hθc : ContinuousAt θ 0 := hθ.continuousAt (closedBall_mem_nhds _ hε)
  have hκ : Tendsto (fun z => θ z * k z) (𝓝[≠] 0) (𝓝 (θ 0 * k 0)) :=
    (hθc.mul hk.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hκ0 : θ 0 * k 0 ≠ 0 := mul_ne_zero (hθ0 0 (mem_closedBall_self hε.le)) hk0
  have hform : ∀ᶠ z in 𝓝 (0:ℂ), d z = z ^ m * (θ z * k z) := by
    filter_upwards [hb, hhk] with z h1 h2
    rw [hd z h1, h2, sub_zero, smul_eq_mul]; ring
  have hm : 2 ≤ m := by
    by_contra hcon
    have hm1 : m ≤ 1 := by omega
    have h1 : Tendsto (fun z : ℂ => C * ‖z‖ ^ (2 - m)) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun z : ℂ => C * ‖z‖ ^ (2 - m) := by fun_prop
      have := this.tendsto 0
      rw [norm_zero, zero_pow (by omega), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => ‖θ z * k z‖) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
      filter_upwards [hform.filter_mono nhdsWithin_le_nhds, hC.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z a1 a2 a3
      have hz : 0 < ‖z‖ := norm_pos_iff.2 a3
      rw [a1, norm_mul, norm_pow] at a2
      have e : ‖z‖ ^ 2 = ‖z‖ ^ m * ‖z‖ ^ (2 - m) := by rw [← pow_add]; congr 1; omega
      rw [e] at a2
      have hp : 0 < ‖z‖ ^ m := pow_pos hz _
      refine le_of_mul_le_mul_left ?_ hp
      linarith
    exact hκ0 (norm_eq_zero.1 (tendsto_nhds_unique hκ.norm h2))
  refine ⟨m - 2, _, _, hκ0, hκ, ?_⟩
  filter_upwards [hform.filter_mono nhdsWithin_le_nhds] with z hz
  rw [hz]; congr 2; omega

end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics MeasureTheory
open scoped ContDiff NNReal

/-- everything we need about the root coordinate and good radii -/
private structure Good (R : ℝ) (f g : ℂ → ℂ) (μ ν : ℂ → ℂ →L[ℝ] ℂ) (K : ℝ) (a : ℂ) (n : ℕ)
    (r c Cg : ℝ) (ψ : ℂ → ℂ) : Prop where
  P : Pair R f g μ ν K
  hr : 0 < r
  hrR : r ≤ R
  hc : 0 < c
  ha : a ≠ 0
  ψ0 : ψ 0 = 0
  ψpow : ∀ z ∈ ball (0:ℂ) r, a * ψ z ^ (n+1) = f z
  ψbd : ∀ z ∈ ball (0:ℂ) r, ∀ w ∈ ball (0:ℂ) r, 3/4 * ‖z - w‖ ≤ ‖ψ z - ψ w‖ ∧
      ‖ψ z - ψ w‖ ≤ 5/4 * ‖z - w‖
  sheets : ∃ s > (0:ℝ), s ≤ r ∧ ∀ e : ℂ, ‖e‖ = 1 → ∃ σ : ℂ → ℂ, ∀ z ∈ ball (0:ℂ) s,
      σ z ∈ ball (0:ℂ) r ∧ ψ (σ z) = e * ψ z
  ψlim : Tendsto (fun z => ψ z / z) (𝓝[≠] 0) (𝓝 1)
  lo : ∀ z ∈ ball (0:ℂ) r, ∀ x, c * ‖z‖ ^ n * ‖x‖ ≤ ‖fderiv ℝ f z x‖
  hi : ∀ z ∈ ball (0:ℂ) r, ‖fderiv ℝ f z 1‖ ≤ 3 * c * ‖z‖ ^ n
  dg : ∀ z ∈ ball (0:ℂ) r, ‖fderiv ℝ g z‖ ≤ 1
  gq : ∀ z ∈ ball (0:ℂ) r, ‖g z‖ ≤ Cg * ‖z‖ ^ 2

section
variable {R : ℝ} {f g : ℂ → ℂ} {μ ν : ℂ → ℂ →L[ℝ] ℂ} {K : ℝ} {a : ℂ} {n : ℕ} {r c Cg : ℝ} {ψ : ℂ → ℂ}

private lemma Good.sheet (H : Good R f g μ ν K a n r c Cg ψ) {e : ℂ} (he : ‖e‖ = 1) (he1 : e ≠ 1)
    (hen : e ^ (n+1) = 1) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) {σ : ℂ → ℂ}
    (hσ : ∀ z ∈ ball (0:ℂ) s, σ z ∈ ball (0:ℂ) r ∧ ψ (σ z) = e * ψ z) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ κ : ℂ → ℂ, ∃ κ₀ : ℂ, κ₀ ≠ 0 ∧ Tendsto κ (𝓝[≠] 0) (𝓝 κ₀) ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), DQ g z (σ z) = z ^ m * κ z := by
  have hsub : ball (0:ℂ) s ⊆ ball 0 r := ball_subset_ball hsr
  have hrR : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball H.hrR
  have h0r : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self H.hr
  have h0s : (0:ℂ) ∈ ball (0:ℂ) s := mem_ball_self hs
  have bd0 : ∀ z ∈ ball (0:ℂ) r, 3/4 * ‖z‖ ≤ ‖ψ z‖ ∧ ‖ψ z‖ ≤ 5/4 * ‖z‖ := fun z hz => by
    simpa [H.ψ0] using H.ψbd z hz 0 h0r
  have hσn : ∀ z ∈ ball (0:ℂ) s, ‖ψ (σ z)‖ = ‖ψ z‖ := fun z hz => by
    rw [(hσ z hz).2, norm_mul, he, one_mul]
  have up : ∀ z ∈ ball (0:ℂ) s, ‖σ z‖ ≤ 5/3 * ‖z‖ := fun z hz => by
    linarith [(bd0 _ (hσ z hz).1).1, (bd0 z (hsub hz)).2, hσn z hz]
  have dn : ∀ z ∈ ball (0:ℂ) s, ‖z‖ ≤ 5/3 * ‖σ z‖ := fun z hz => by
    linarith [(bd0 _ (hσ z hz).1).2, (bd0 z (hsub hz)).1, hσn z hz]
  have hσ0 : σ 0 = 0 := by
    have := up 0 h0s
    simpa using this
  have hfσ : ∀ z ∈ ball (0:ℂ) s, f (σ z) = f z := fun z hz => by
    rw [← H.ψpow _ (hσ z hz).1, (hσ z hz).2, mul_pow, hen, one_mul, H.ψpow z (hsub hz)]
  have hσL : LipschitzOnWith 2 σ (ball 0 s) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := (H.ψbd _ (hσ z hz).1 _ (hσ w hw).1).1
    have h2 := (H.ψbd z (hsub hz) w (hsub hw)).2
    rw [(hσ z hz).2, (hσ w hw).2, ← mul_sub, norm_mul, he, one_mul] at h1
    have := norm_nonneg (z - w)
    push_cast; linarith
  have hdiffg : ∀ z ∈ ball (0:ℂ) r, DifferentiableAt ℝ g z := fun z hz =>
    (H.P.hg.contDiffAt (isOpen_ball.mem_nhds (hrR hz))).differentiableAt (by simp)
  have hgL : LipschitzOnWith 1 g (ball 0 r) :=
    (convex_ball (0:ℂ) r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) hdiffg H.dg
  set d : ℂ → ℂ := fun z => g z - g (σ z) with hd
  have hdL : LipschitzOnWith (1 + 1 * 2) d (ball 0 s) :=
    (hgL.mono hsub).sub (hgL.comp hσL fun z hz => (hσ z hz).1)
  have hσne : ∀ z ∈ ball (0:ℂ) s, z ≠ 0 → σ z ≠ z := by
    intro z hz hz0 h
    have h1 := (hσ z hz).2
    rw [h] at h1
    have h2 : ψ z ≠ 0 := by
      rw [← norm_pos_iff]
      have := (bd0 z (hsub hz)).1
      have := norm_pos_iff.2 hz0
      linarith
    exact he1 (mul_right_cancel₀ h2 (by rw [← h1, one_mul]))
  have hdne : ∀ z ∈ ball (0:ℂ) s, z ≠ 0 → d z ≠ 0 := by
    intro z hz hz0 h
    exact hσne z hz hz0 (H.P.inj z (hrR (hsub hz)) _ (hrR (hσ z hz).1) (hfσ z hz).symm
      (sub_eq_zero.1 h)).symm
  -- the almost everywhere Cauchy–Riemann inequality
  have hpt : ∀ z ∈ ball (0:ℂ) s, z ≠ 0 → DifferentiableAt ℝ σ z →
      ‖fderiv ℝ d z 1 + Complex.I * fderiv ℝ d z Complex.I‖
        ≤ (K * (3 * c * r ^ n) + 1 * (K * 3 * (5/3) ^ n)) * ‖d z‖ := by
    intro z hz hz0 hσd
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hwn : 0 < ‖σ z‖ := by linarith [dn z hz]
    have hev : f ∘ σ =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hfσ y hy
    have hB0 : 0 < c * ‖σ z‖ ^ n := mul_pos H.hc (pow_pos hwn _)
    have key := H.P.dbar_sheet (hrR (hsub hz)) (hrR (hσ z hz).1) hσd hev
      hB0 (H.hi z (hsub hz)) (H.lo _ (hσ z hz).1) (H.dg _ (hσ z hz).1)
    refine key.trans ?_
    have hK := H.P.hK
    have hc := H.hc
    have hzr : ‖z‖ ≤ r := by simpa using (mem_ball.1 (hsub hz)).le
    have h1 : K * (3 * c * ‖z‖ ^ n) / (c * ‖σ z‖ ^ n) ≤ K * 3 * (5/3) ^ n := by
      rw [div_le_iff₀ hB0]
      have : ‖z‖ ^ n ≤ (5/3 * ‖σ z‖) ^ n := by gcongr; exact dn z hz
      rw [mul_pow] at this
      calc K * (3 * c * ‖z‖ ^ n) ≤ K * (3 * c * ((5/3) ^ n * ‖σ z‖ ^ n)) := by gcongr
        _ = _ := by ring
    gcongr
  have hae : ∀ᵐ z ∂(volume.restrict (ball (0:ℂ) s)),
      ‖fderiv ℝ d z 1 + Complex.I * fderiv ℝ d z Complex.I‖
        ≤ (K * (3 * c * r ^ n) + 1 * (K * 3 * (5/3) ^ n)) * ‖d z‖ := by
    rw [ae_restrict_iff' measurableSet_ball]
    have h1 : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball (0:ℂ) s → DifferentiableWithinAt ℝ σ (ball 0 s) z :=
      hσL.ae_differentiableWithinAt_of_mem
    have h2 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [h1, h2] with z h3 h4 hz
    exact hpt z hz h4 ((h3 hz).differentiableAt (isOpen_ball.mem_nhds hz))
  obtain ⟨ε, hε, hεs, θ, h, hθ, hθ0, hh, hfac⟩ :=
    JHolomorphic.exists_factorization_of_lipschitzOnWith_norm_dbar_le d 0 s hs _ hdL _ hae
  have hbs : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) s := ball_mem_nhds _ hs
  have hbs' : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ball (0:ℂ) s := hbs.filter_mono nhdsWithin_le_nhds
  have hne0 : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hCg : 0 ≤ Cg := by
    have h2 : ((r/2 : ℝ):ℂ) ∈ ball (0:ℂ) r := by
      simp [abs_of_pos H.hr]; exact H.hr
    have h1 := (norm_nonneg _).trans (H.gq _ h2)
    have h3 : 0 < ‖((r/2 : ℝ):ℂ)‖ ^ 2 := by
      have := H.hr
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
    exact nonneg_of_mul_nonneg_left h1 h3
  obtain ⟨m, κ, κ₀, hκ0, hκ, hform⟩ := order_form (d := d) (C := 4 * Cg) hε hθ hθ0 hh hfac
    (by filter_upwards [hbs', hne0] with z h1 h2 using hdne z h1 h2)
    (by
      filter_upwards [hbs] with z hz
      have h1 := H.gq z (hsub hz)
      have h2 := H.gq _ (hσ z hz).1
      have h3 : ‖σ z‖ ^ 2 ≤ (5/3 * ‖z‖) ^ 2 := by gcongr; exact up z hz
      calc ‖d z‖ ≤ ‖g z‖ + ‖g (σ z)‖ := norm_sub_le _ _
        _ ≤ Cg * ‖z‖ ^ 2 + Cg * (5/3 * ‖z‖) ^ 2 := by
            refine add_le_add h1 (h2.trans ?_); gcongr
        _ ≤ 4 * Cg * ‖z‖ ^ 2 := by nlinarith [mul_nonneg hCg (sq_nonneg ‖z‖)])
  -- the denominators
  have hσt : Tendsto σ (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun z : ℂ => 5/3 * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
        have : Continuous fun z : ℂ => 5/3 * ‖z‖ := by fun_prop
        have := this.tendsto 0
        rw [norm_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact squeeze_zero_norm' (by filter_upwards [hbs'] with z hz using up z hz) h1
    · filter_upwards [hbs', hne0] with z h1 h2
      have := dn z h1
      have := norm_pos_iff.2 h2
      exact norm_pos_iff.1 (by linarith)
  have hψne : ∀ᶠ z in 𝓝[≠] (0:ℂ), ψ z ≠ 0 := by
    filter_upwards [hbs', hne0] with z h1 h2
    have := (bd0 z (hsub h1)).1
    have := norm_pos_iff.2 h2
    exact norm_pos_iff.1 (by linarith)
  have hq : Tendsto (fun z => σ z / z) (𝓝[≠] 0) (𝓝 e) := by
    have h1 := ((H.ψlim.comp hσt).inv₀ one_ne_zero).mul (H.ψlim.const_mul e)
    rw [inv_one, one_mul, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hbs', hne0, hψne, hσt.eventually hne0] with z a1 a2 a3 a4
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    simp only [Function.comp_apply, (hσ z a1).2]
    field_simp
  have hden : Tendsto (fun z => 1 - σ z / z) (𝓝[≠] 0) (𝓝 (1 - e)) := hq.const_sub 1
  have he' : 1 - e ≠ 0 := sub_ne_zero.2 (Ne.symm he1)
  refine ⟨m + 1, by omega, fun z => κ z / (1 - σ z / z), κ₀ / (1 - e), div_ne_zero hκ0 he',
    hκ.div hden he', ?_⟩
  filter_upwards [hform, hbs', hne0, hden.eventually_ne he'] with z a1 a2 a3 a4
  unfold DQ
  rw [if_neg (hσne z a2 a3)]
  change d z / _ = _
  have : z - σ z = z * (1 - σ z / z) := by field_simp
  rw [a1, this, pow_succ, pow_succ]
  field_simp

end
end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics MeasureTheory
open scoped ContDiff NNReal

private lemma exists_good {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ} {μ ν : ℂ → ℂ →L[ℝ] ℂ} {K : ℝ} {a : ℂ} {n : ℕ}
    (P : Pair R f g μ ν K) (A : Asy f a n) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hdg : fderiv ℝ g 0 = 0) : ∃ r c Cg : ℝ, ∃ ψ, Good R f g μ ν K a n r c Cg ψ := by
  have h0R : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  have hfs : ContDiffAt ℝ ∞ f 0 := P.hb.smooth.contDiffAt (isOpen_ball.mem_nhds h0R)
  have hgs : ContDiffAt ℝ ∞ g 0 := P.hg.contDiffAt (isOpen_ball.mem_nhds h0R)
  obtain ⟨r1, hr1, ψ, hψ0, hψp, hψd, hψl⟩ := A.exists_root (eventually_diff hfs) hf0
  set c' : ℂ := ((n+1 : ℕ):ℂ) * a with hc'
  have hc'0 : c' ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) A.ha
  have hc'p : 0 < ‖c'‖ := norm_pos_iff.2 hc'0
  obtain ⟨C, hC0, hC⟩ := A.h1.exists_nonneg
  have hflat : Flat 2 g := by
    refine flat_succ_iff.2 ⟨hg0, flat_succ_iff.2 ⟨hdg, fun k hk => by omega⟩⟩
  obtain ⟨Cg, hCg⟩ := (isBigO_of_flat 2 hgs hflat).bound
  have hdgc : ∀ᶠ z in 𝓝 (0:ℂ), ‖fderiv ℝ g z‖ ≤ 1 := by
    have h1 : Tendsto (fun z => ‖fderiv ℝ g z‖) (𝓝 0) (𝓝 ‖fderiv ℝ g 0‖) :=
      (contDiffAt_fderiv hgs).continuousAt.norm
    rw [hdg, norm_zero] at h1
    exact (h1.eventually_lt_const one_pos).mono fun _ h => h.le
  have hsm : ∀ᶠ z in 𝓝 (0:ℂ), C * ‖z‖ ≤ ‖c'‖ / 2 := by
    have h1 : Tendsto (fun z : ℂ => C * ‖z‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun z : ℂ => C * ‖z‖ := by fun_prop
      simpa using this.tendsto 0
    exact (h1.eventually_lt_const (half_pos hc'p)).mono fun _ h => h.le
  obtain ⟨r2, hr2, H2⟩ := Metric.eventually_nhds_iff_ball.1 (hC.bound.and (hCg.and (hdgc.and hsm)))
  set r := min (min r1 r2) R with hr
  have hrp : 0 < r := lt_min (lt_min hr1 hr2) hR
  have s1 : ball (0:ℂ) r ⊆ ball 0 r1 :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : ball (0:ℂ) r ⊆ ball 0 r2 :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hdf : ∀ z ∈ ball (0:ℂ) r, ∀ x, ‖fderiv ℝ f z x - c' * z ^ n * x‖ ≤ ‖c'‖/2 * ‖z‖ ^ n * ‖x‖ := by
    intro z hz x
    obtain ⟨h1, -, -, h4⟩ := H2 z (s2 hz)
    rw [norm_pow, norm_norm] at h1
    have h5 := (fderiv ℝ f z - ContinuousLinearMap.mul ℝ ℂ (((n+1 : ℕ):ℂ) * a * z ^ n)).le_opNorm x
    have h6 : (fderiv ℝ f z - ContinuousLinearMap.mul ℝ ℂ (((n+1 : ℕ):ℂ) * a * z ^ n)) x
      = fderiv ℝ f z x - c' * z ^ n * x := rfl
    rw [h6] at h5
    refine h5.trans ?_
    gcongr
    refine h1.trans ?_
    calc C * ‖z‖ ^ (n+1) = (C * ‖z‖) * ‖z‖ ^ n := by ring
      _ ≤ _ := by gcongr
  obtain ⟨hbd, hsh⟩ := exists_sheets hrp hψ0 (fun z hz => hψd z (s1 hz))
  refine ⟨r, ‖c'‖/2, Cg, ψ, ⟨P, hrp, min_le_right _ _, half_pos hc'p, A.ha, hψ0,
    fun z hz => hψp z (s1 hz), hbd, hsh, hψl, fun z hz x => ?_, fun z hz => ?_,
    fun z hz => (H2 z (s2 hz)).2.2.1, fun z hz => ?_⟩⟩
  · have h1 := hdf z hz x
    have h2 := norm_sub_norm_le (c' * z ^ n * x) (fderiv ℝ f z x)
    rw [norm_sub_rev, norm_mul, norm_mul, norm_pow] at h2
    linarith
  · have h1 := hdf z hz 1
    have h2 := norm_le_norm_add_norm_sub' (fderiv ℝ f z 1) (c' * z ^ n * 1)
    rw [norm_mul, norm_mul, norm_pow] at h2
    simp only [norm_one, mul_one] at h1 h2
    linarith
  · have := (H2 z (s2 hz)).2.1
    rwa [norm_pow, norm_norm] at this

section
variable {R : ℝ} {f g : ℂ → ℂ} {μ ν : ℂ → ℂ →L[ℝ] ℂ} {K : ℝ} {a : ℂ} {n : ℕ} {r c Cg : ℝ} {ψ : ℂ → ℂ}

private lemma Good.QQ_form (H : Good R f g μ ν K a n r c Cg ψ) (hn : 1 ≤ n) {R1 : ℝ} (hR1 : 0 < R1)
    (hR1r : R1 ≤ r) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ κ : ℂ → ℂ, ∃ κ₀ : ℂ, κ₀ ≠ 0 ∧ Tendsto κ (𝓝[≠] 0) (𝓝 κ₀) ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), QQ R1 f g z = z ^ M * κ z := by
  classical
  obtain ⟨s, hs, hsr, hsheet⟩ := H.sheets
  set U := Polynomial.nthRootsFinset (n+1) (1:ℂ) with hU
  have hUm : ∀ e, e ∈ U ↔ e ^ (n+1) = 1 := fun e => by
    rw [hU, Polynomial.mem_nthRootsFinset (Nat.succ_pos n)]
  have hUn : ∀ e ∈ U, ‖e‖ = 1 := fun e he =>
    Complex.norm_eq_one_of_pow_eq_one ((hUm e).1 he) (Nat.succ_ne_zero n)
  have hUc : U.card = n + 1 :=
    (Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)).card_nthRootsFinset
  have h1U : (1:ℂ) ∈ U := (hUm 1).2 (one_pow _)
  choose! σ hσ using fun e (he : e ∈ U) => hsheet e (hUn e he)
  have hsh : ∀ e ∈ U.erase 1, ∃ m : ℕ, 1 ≤ m ∧ ∃ κ : ℂ → ℂ, ∃ κ₀ : ℂ, κ₀ ≠ 0 ∧
      Tendsto κ (𝓝[≠] 0) (𝓝 κ₀) ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), DQ g z (σ e z) = z ^ m * κ z := by
    intro e he
    have he' := Finset.mem_erase.1 he
    exact H.sheet (hUn e he'.2) he'.1 ((hUm e).1 he'.2) hs hsr (hσ e he'.2)
  choose! m hm κ κ₀ hκ0 hκ hform using hsh
  refine ⟨∑ e ∈ U.erase 1, m e, ?_, fun z => ∏ e ∈ U.erase 1, κ e z, ∏ e ∈ U.erase 1, κ₀ e,
    Finset.prod_ne_zero_iff.2 hκ0, tendsto_finset_prod _ hκ, ?_⟩
  · have hcard : 0 < (U.erase 1).card := by rw [Finset.card_erase_of_mem h1U, hUc]; omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 hcard
    exact (hm e he).trans (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) he)
  have hall : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ e ∈ U.erase 1, DQ g z (σ e z) = z ^ m e * κ e z :=
    (Filter.eventually_all_finset _).2 hform
  have hsm : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ball (0:ℂ) (min s (3/5 * R1)) :=
    (ball_mem_nhds _ (lt_min hs (by positivity)) : _ ∈ 𝓝 (0:ℂ)) |> mem_nhdsWithin_of_mem_nhds
  have h0r : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self H.hr
  have hrR : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball H.hrR
  have bd0 : ∀ z ∈ ball (0:ℂ) r, 3/4 * ‖z‖ ≤ ‖ψ z‖ ∧ ‖ψ z‖ ≤ 5/4 * ‖z‖ := fun z hz => by
    simpa [H.ψ0] using H.ψbd z hz 0 h0r
  have hinj : ∀ z ∈ ball (0:ℂ) r, ∀ w ∈ ball (0:ℂ) r, ψ z = ψ w → z = w := by
    intro z hz w hw h
    have := (H.ψbd z hz w hw).1
    rw [h, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  filter_upwards [hall, hsm, self_mem_nhdsWithin] with z h1 h2 h3
  have hz0 : z ≠ 0 := h3
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzm : ‖z‖ < min s (3/5 * R1) := by simpa using h2
  have hzs : z ∈ ball (0:ℂ) s := by simpa using hzm.trans_le (min_le_left _ _)
  have hzr : z ∈ ball (0:ℂ) r := ball_subset_ball hsr hzs
  have hzR1 : ‖z‖ < 3/5 * R1 := hzm.trans_le (min_le_right _ _)
  have hψz : 0 < ‖ψ z‖ := by linarith [(bd0 z hzr).1]
  have hψz0 : ψ z ≠ 0 := norm_pos_iff.1 hψz
  have hw : ∀ e ∈ U, σ e z ∈ ball (0:ℂ) r ∧ ψ (σ e z) = e * ψ z := fun e he => hσ e he z hzs
  have hset : roots R1 f (f z) = ↑(U.image fun e => σ e z) := by
    ext w
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hw1, hw2⟩
      have hwr : w ∈ ball (0:ℂ) r := by simpa using hw1.trans_le hR1r
      have h4 : ψ w ^ (n+1) = ψ z ^ (n+1) := by
        have := H.ψpow w hwr
        rw [hw2, ← H.ψpow z hzr] at this
        exact mul_left_cancel₀ H.ha this
      have he : ψ w / ψ z ∈ U := by
        rw [hUm, div_pow, h4, div_self (pow_ne_zero _ hψz0)]
      refine ⟨_, he, hinj _ (hw _ he).1 w hwr ?_⟩
      rw [(hw _ he).2, div_mul_cancel₀ _ hψz0]
    · rintro ⟨e, he, rfl⟩
      obtain ⟨h5, h6⟩ := hw e he
      refine ⟨?_, ?_⟩
      · have h7 := (bd0 _ h5).1
        rw [h6, norm_mul, hUn e he, one_mul] at h7
        linarith [(bd0 z hzr).2]
      · rw [← H.ψpow _ h5, h6, mul_pow, (hUm e).1 he, one_mul, H.ψpow z hzr]
  have hfin : (roots R1 f (f z)).Finite := by rw [hset]; exact Finset.finite_toSet _
  have hto : hfin.toFinset = U.image fun e => σ e z := by
    ext w; rw [Set.Finite.mem_toFinset, hset, Finset.mem_coe]
  have hσ1 : σ 1 z = z := hinj _ (hw 1 h1U).1 z hzr (by rw [(hw 1 h1U).2, one_mul])
  have hσi : Set.InjOn (fun e => σ e z) U := by
    intro e he e' he' h
    have h5 := (hw e he).2
    have h : σ e z = σ e' z := h
    rw [h, (hw e' he').2] at h5
    exact (mul_right_cancel₀ hψz0 h5).symm
  have hmult : ∀ e ∈ U, mult f (σ e z) = 1 := by
    intro e he
    obtain ⟨h5, h6⟩ := hw e he
    have h7 : 0 < ‖σ e z‖ := by
      have := (bd0 _ h5).2
      rw [h6, norm_mul, hUn e he, one_mul] at this
      linarith
    refine mult_eq ?_
    have := H.P.hb.locWind_one (hrR h5) (fun h0 => by
      have h8 := H.lo _ h5 1
      rw [h0] at h8
      simp only [ContinuousLinearMap.zero_apply, norm_zero, norm_one, mul_one] at h8
      have := mul_pos H.hc (pow_pos h7 n)
      linarith)
    exact_mod_cast this
  rw [QQ, dif_pos hfin, hto, Finset.prod_image hσi, ← Finset.mul_prod_erase U _ h1U]
  have e1 : ex f z (σ 1 z) = 0 := by rw [ex, hmult 1 h1U, if_pos hσ1]
  rw [e1, pow_zero, one_mul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  have he' := Finset.mem_erase.1 he
  have hne : σ e z ≠ z := fun h => he'.1 (hσi he'.2 h1U (by
    change σ e z = σ 1 z
    rw [h, hσ1]))
  rw [ex, hmult e he'.2, if_neg hne, tsub_zero, pow_one, h1 e he]

/-- the case where the projection is unbranched is impossible for an injective map -/
private lemma Good.false_of_const (H : Good R f g μ ν K a n r c Cg ψ) (hn : 1 ≤ n)
    (hinj : ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, f z = f w → z = w) : False := by
  obtain ⟨s, hs, hsr, hsheet⟩ := H.sheets
  have hprim := Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)
  set e := Complex.exp (2 * Real.pi * Complex.I / ((n+1 : ℕ):ℂ))
  have he : e ^ (n+1) = 1 := hprim.pow_eq_one
  have he1 : e ≠ 1 := hprim.ne_one (by omega)
  obtain ⟨σ, hσ⟩ := hsheet e (Complex.norm_eq_one_of_pow_eq_one he (Nat.succ_ne_zero n))
  have hrR : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball H.hrR
  have hz : ((s/2 : ℝ):ℂ) ∈ ball (0:ℂ) s := by simp [abs_of_pos hs]; exact hs
  set z := ((s/2 : ℝ):ℂ) with hzdef
  have hzr := ball_subset_ball hsr hz
  obtain ⟨h1, h2⟩ := hσ z hz
  have hfe : f (σ z) = f z := by
    rw [← H.ψpow _ h1, h2, mul_pow, he, one_mul, H.ψpow z hzr]
  have h3 := hinj _ (hrR h1) _ (hrR hzr) hfe
  rw [h3] at h2
  have h4 := (H.ψbd z hzr 0 (mem_ball_self H.hr)).1
  rw [H.ψ0, sub_zero, sub_zero] at h4
  have h5 : 0 < ‖z‖ := by
    rw [hzdef, Complex.norm_real]; exact norm_pos_iff.2 (by positivity)
  have h6 : ψ z ≠ 0 := norm_pos_iff.1 (by linarith)
  exact he1 (mul_right_cancel₀ h6 (by rw [← h2, one_mul]))

end
end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics
open scoped ContDiff NNReal

private lemma Belt.zero_of_flat {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ)
    (hfl : ∀ N, Flat N f) : f =ᶠ[𝓝 0] 0 := by
  have hfs : ContDiffAt ℝ ∞ f 0 := h.smooth.contDiffAt (ball_mem_nhds _ hR)
  have hmaps : ∀ z ∈ ball (0:ℂ) 1, (R:ℂ) * z ∈ ball (0:ℂ) R := fun z hz => by
    have h1 : ‖z‖ < 1 := by simpa using hz
    simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  have hsc : ContDiff ℝ ∞ fun z : ℂ => (R:ℂ) * z := contDiff_const.mul contDiff_id
  obtain ⟨ε, hε, C, k, hk, hcmp⟩ := JHolomorphic.exists_holomorphic_norm_comparable_of_norm_dbar_le
    (E := ℂ) 1 (Complex.finrank_real_complex) (fun z => μ (R * z))
    (h.smu.comp hsc.contDiffOn hmaps) (fun z hz => by
      ext1 x; simpa using h.sq _ (hmaps z hz) x)
    (fun z => f (R * z)) (h.smooth.comp hsc.contDiffOn hmaps) 1 0 one_pos (fun z hz => by
      have hd : HasFDerivAt f (fderiv ℝ f (R * z)) (R * z) :=
        ((h.smooth.contDiffAt (isOpen_ball.mem_nhds (hmaps z hz))).differentiableAt (by simp)).hasFDerivAt
      have hl : HasFDerivAt (fun z : ℂ => (R:ℂ) * z) (R • ContinuousLinearMap.id ℝ ℂ) z := by
        have := (R • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := z)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        simp
      have h1 := (hd.comp z hl).fderiv
      change fderiv ℝ (fun z => f (R * z)) z = _ at h1
      rw [h1]
      have h2 := h.eq _ (hmaps z hz)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      rw [← smul_add, h2]; simp)
  have hk0 : k =ᶠ[𝓝 0] 0 := by
    refine JHolomorphic.eventuallyEq_zero_of_forall_norm_le_pow ε hε k hk fun N => ?_
    obtain ⟨C', hC'0, hC'⟩ := (isBigO_of_flat N hfs (hfl N)).exists_nonneg
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 hC'.bound
    refine ⟨|C| * (C' * R ^ N), min ε (δ / R), lt_min hε (by positivity), fun z hz => ?_⟩
    have hz1 : ‖z‖ < min ε (δ / R) := by simpa using hz
    have hz2 : ‖z‖ < δ / R := hz1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hR] at hz2
    have h1 := (hcmp z (by simpa using hz1.trans_le (min_le_left _ _))).1
    have h2 := H ((R:ℂ) * z) (by
      simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    rw [norm_pow, norm_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow] at h2
    calc ‖k z‖ ≤ C * ‖f (R * z)‖ := h1
      _ ≤ |C| * ‖f (R * z)‖ := by gcongr; exact le_abs_self C
      _ ≤ |C| * (C' * (R ^ N * ‖z‖ ^ N)) := by gcongr
      _ = _ := by ring
  have h1 : ∀ᶠ z in 𝓝 (0:ℂ), f (R * z) = 0 := by
    filter_upwards [hk0, ball_mem_nhds (0:ℂ) hε] with z a1 a2
    have := (hcmp z a2).2
    rw [a1] at this
    simpa using this
  have h2 : Tendsto (fun z : ℂ => (R:ℂ)⁻¹ * z) (𝓝 0) (𝓝 0) := by
    have : Continuous fun z : ℂ => (R:ℂ)⁻¹ * z := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h2.eventually h1] with z hz
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rwa [mul_inv_cancel_left₀ hR'] at hz

private lemma Belt.exists_asy {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} {μ : ℂ → ℂ →L[ℝ] ℂ} (h : Belt R f μ)
    (hμ0 : ∀ x, μ 0 x = Complex.I * x) (hf0 : f 0 = 0) (hdf : fderiv ℝ f 0 = 0) :
    f =ᶠ[𝓝 0] 0 ∨ ∃ n, 1 ≤ n ∧ ∃ a, Asy f a n := by
  classical
  have h0R : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  have hfs : ContDiffAt ℝ ∞ f 0 := h.smooth.contDiffAt (ball_mem_nhds _ hR)
  have hμs : ContDiffAt ℝ ∞ μ 0 := h.smu.contDiffAt (ball_mem_nhds _ hR)
  by_cases hall : ∀ N, Flat N f
  · exact Or.inl (h.zero_of_flat hR hall)
  · right
    have h2 : Flat 2 f :=
      flat_succ_iff.2 ⟨hf0, flat_succ_iff.2 ⟨hdf, fun k hk => by omega⟩⟩
    have hex : ∃ N, ¬ Flat N f := by push Not at hall; exact hall
    set N := Nat.find hex with hN
    have hN1 : ¬ Flat N f := Nat.find_spec hex
    have hN2 : ∀ m < N, Flat m f := fun m hm => not_not.1 (Nat.find_min hex hm)
    have hN3 : 3 ≤ N := by
      by_contra hlt
      exact hN1 fun k hk => h2 k (by omega)
    obtain ⟨n, hn⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have hfl : Flat (n+1) f := hN2 _ (by omega)
    set B : ℂ → ℂ →L[ℝ] ℂ := fun z => ContinuousLinearMap.mul ℝ ℂ Complex.I - μ z with hB
    have hBs : ContDiffAt ℝ ∞ B 0 := contDiffAt_const.sub hμs
    have hB0 : B 0 = 0 := by
      ext1 x; simp [hB, hμ0]
    have hdt : Flat n (fun z => fderiv ℝ f z Complex.I) :=
      flat_clm (contDiffAt_fderiv hfs) (flat_succ_iff.1 hfl).2
        (ContinuousLinearMap.apply ℝ ℂ Complex.I)
    have hdb : Flat (n+1) (dbar f) := by
      refine flat_congr ?_ (flat_bilin hBs ((contDiffAt_fderiv hfs).clm_apply contDiffAt_const) hB0 hdt)
      filter_upwards [ball_mem_nhds (0:ℂ) hR] with z hz
      have := h.eq z hz
      simp only [hB, dbar, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply']
      linear_combination -this
    obtain ⟨a, h3, h4, h5⟩ := asym_aux (n+1) f hfs hfl hdb
    refine ⟨n, by omega, a, ⟨fun ha => hN1 ?_, h3, h5 n rfl⟩⟩
    rw [hn]; exact h4 ha

end InjLim
end


section
namespace InjLim
open Metric Filter Topology Asymptotics
open scoped ContDiff NNReal
open FiniteEnergyPlane

private lemma cr_of_crit {L M : ℂ →L[ℝ] ℂ} {ν : ℂ →L[ℝ] ℂ} (h : L 1 + Complex.I * L Complex.I + ν (M Complex.I) = 0)
    (hM : M = 0) : L Complex.I = Complex.I * L 1 := by
  rw [hM, ContinuousLinearMap.zero_apply, map_zero, add_zero] at h
  linear_combination (-Complex.I) * h + L Complex.I * Complex.I_sq

/-- `g` holomorphic near `0`, injective, with vanishing derivative: impossible. -/
private lemma no_inj_hol {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (hcr : ∀ z ∈ ball (0:ℂ) R, fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I = 0)
    (hg0 : g 0 = 0) (hdg : fderiv ℝ g 0 = 0)
    (hinj : ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, g z = g w → z = w) : False := by
  set μ : ℂ → ℂ →L[ℝ] ℂ := fun _ => ContinuousLinearMap.mul ℝ ℂ Complex.I with hμ
  have hb : Belt R g μ :=
    { smooth := hg, smu := contDiffOn_const
      sq := fun w _ x => by simp [hμ, ← mul_assoc]
      near := fun w _ x => by simp [hμ]
      eq := fun w hw => by simpa [hμ] using hcr w hw }
  have P : Pair R g (fun _ => 0) μ (fun _ => 0) 0 :=
    { hb := hb, hg := contDiffOn_const, heq := by simp, hνμ := by simp, hK := le_rfl
      hμL := by simp [hμ], hνL := by simp, inj := fun z hz w hw h _ => hinj z hz w hw h }
  rcases hb.exists_asy hR (by simp [hμ]) hg0 hdg with h0 | ⟨n, hn, a, A⟩
  · obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 h0
    have hm : 0 < min δ R := lt_min hδ hR
    have hz : ‖((min δ R / 2 : ℝ):ℂ)‖ = min δ R / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := hinj ((min δ R / 2 : ℝ):ℂ) (by
      rw [mem_ball_zero_iff, hz]; linarith [min_le_right δ R]) 0 (mem_ball_self hR) (by
        rw [hg0, H _ (by rw [mem_ball_zero_iff, hz]; linarith [min_le_left δ R])]; rfl)
    rw [h1, norm_zero] at hz
    linarith
  · obtain ⟨r, c, Cg, ψ, G⟩ := exists_good hR P A hg0 rfl (by simp)
    exact G.false_of_const hn hinj

/-- The planar contradiction. -/
private theorem planar {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ} {μ ν : ℂ → ℂ →L[ℝ] ℂ} {K : ℝ}
    (P : Pair R f g μ ν K) (hμ0 : ∀ x, μ 0 x = Complex.I * x)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hdf : fderiv ℝ f 0 = 0) (hdg : fderiv ℝ g 0 = 0)
    {F G : ℕ → ℂ → ℂ} {μs νs : ℕ → ℂ → ℂ →L[ℝ] ℂ}
    (hB : ∀ᶠ k in atTop, Belt R (F k) (μs k) ∧ ContDiffOn ℝ 1 (G k) (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, fderiv ℝ (G k) z 1 + Complex.I * fderiv ℝ (G k) z Complex.I
        + νs k z (fderiv ℝ (F k) z Complex.I) = 0) ∧
      (∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, F k z = F k w → G k z = G k w → z = w) ∧
      (∀ z ∈ ball (0:ℂ) R, fderiv ℝ (F k) z = 0 → fderiv ℝ (G k) z ≠ 0))
    (cF : ∀ x ∈ ball (0:ℂ) R, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)))
    (cG : ∀ x ∈ ball (0:ℂ) R, Tendsto (fun p : ℕ × ℂ => G p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)))
    (cG' : ∀ x ∈ ball (0:ℂ) R,
      Tendsto (fun p : ℕ × ℂ => fderiv ℝ (G p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ g x))) :
    False := by
  classical
  rcases P.hb.exists_asy hR hμ0 hf0 hdf with h0 | ⟨n, hn, a, A⟩
  · -- the limit lies in a leaf
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_eventually_nhds.2 h0)
    have hm : 0 < min δ R := lt_min hδ hR
    have s1 : ball (0:ℂ) (min δ R) ⊆ ball 0 R := ball_subset_ball (min_le_right _ _)
    have s2 : ball (0:ℂ) (min δ R) ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
    have hz0 : ∀ z ∈ ball (0:ℂ) (min δ R), f z = 0 := fun z hz => (H z (s2 hz)).self_of_nhds
    refine no_inj_hol hm (P.hg.mono s1) (fun z hz => ?_) hg0 hdg fun z hz w hw h =>
      P.inj z (s1 hz) w (s1 hw) (by rw [hz0 z hz, hz0 w hw]) h
    have h1 := P.heq z (s1 hz)
    have h2 : fderiv ℝ f z = 0 := by
      have : f =ᶠ[𝓝 z] fun _ => (0:ℂ) := H z (s2 hz)
      rw [this.fderiv_eq]; simp
    rwa [h2, ContinuousLinearMap.zero_apply, map_zero, add_zero] at h1
  · obtain ⟨r, c, Cg, ψ, H⟩ := exists_good hR P A hf0 hg0 hdg
    have hr := H.hr
    set R1 := r / 2 with hR1def
    have hR1 : 0 < R1 := by positivity
    have hR1r : R1 < r := by rw [hR1def]; linarith
    have hR1R : R1 < R := hR1r.trans_le H.hrR
    have hlin : ∀ x : ℂ, ‖x‖ < R1 → fderiv ℝ f x = 0 →
        fderiv ℝ g x Complex.I = Complex.I * fderiv ℝ g x 1 := fun x hx h =>
      cr_of_crit (P.heq x (by simpa using hx.trans hR1R)) h
    have hg1 : ContDiffOn ℝ 1 g (ball 0 R) := P.hg.of_le (by simp)
    -- separation
    have hsep : ∀ z w : ℂ, ‖z‖ < 3/5 * R1 → ‖w‖ = R1 → f w ≠ f z := by
      intro z w hz hw h
      have hzr : z ∈ ball (0:ℂ) r := by simp; linarith
      have hwr : w ∈ ball (0:ℂ) r := by simp; linarith
      rw [← H.ψpow z hzr, ← H.ψpow w hwr] at h
      have h1 := congrArg norm (mul_left_cancel₀ H.ha h)
      rw [norm_pow, norm_pow] at h1
      have h2 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero n)).1 h1
      have h3 := (H.ψbd w hwr 0 (mem_ball_self hr)).1
      have h4 := (H.ψbd z hzr 0 (mem_ball_self hr)).2
      rw [H.ψ0, sub_zero, sub_zero] at h3 h4
      linarith
    obtain ⟨M, hM, κ, κ₀, hκ0, hκ, hform⟩ := H.QQ_form hn hR1 hR1r.le
    have hκn : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖κ z - κ₀‖ < ‖κ₀‖ := by
      have := (hκ.sub_const κ₀).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually_lt_const (norm_pos_iff.2 hκ0)
    have hboth := hform.and hκn
    rw [eventually_nhdsWithin_iff] at hboth
    obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hboth
    set ρ := min δ (3/5 * R1) / 2 with hρdef
    have hmin : 0 < min δ (3/5 * R1) := lt_min hδ (by positivity)
    have hρ0 : 0 < ρ := by positivity
    have hρδ : ρ < δ := by have := min_le_left δ (3/5 * R1); rw [hρdef]; linarith
    have hρR : ρ < 3/5 * R1 := by have := min_le_right δ (3/5 * R1); rw [hρdef]; linarith
    have hρR1 : ρ < R1 := by linarith
    have hcirc : ∀ z : ℂ, ‖z‖ = ρ → QQ R1 f g z = z ^ M * κ z ∧ ‖κ z - κ₀‖ < ‖κ₀‖ := fun z hz =>
      Hδ z (by simpa [hz] using hρδ) (by
        rintro rfl; rw [norm_zero] at hz; exact hρ0.ne hz)
    have Hfam : Fam atTop R R1 F G μs f g μ :=
      { hR := hR1R, hb := P.hb, hlin := hlin
        hB := hB.mono fun _ h => h.1
        hG := hB.mono fun _ h => h.2.1.differentiableOn (by simp)
        cF := fun x hx => cF x (by simpa using hx.trans_lt hR1R)
        cG := fun x hx => cG x (by simpa using hx.trans_lt hR1R)
        cG' := fun x hx => cG' x (by simpa using hx.trans_lt hR1R) }
    refine no_wind Hfam hρ0 hρR1 (fun z w hz hw => hsep z w (hz.trans_lt hρR) hw) hg1 ?_ ?_ ?_
      (k := M) (by exact_mod_cast (by omega : M ≠ 0)) ?_
    · filter_upwards [hB] with k hk
      exact ⟨hk.1, hk.2.1, fun x hx h => cr_of_crit (hk.2.2.1 x (by simpa using hx.trans hR1R)) h⟩
    · have hs := Hfam.sep hρR1 fun z w hz hw => hsep z w (hz.trans_lt hρR) hw
      filter_upwards [hB, hs] with k ⟨b1, b2, b3, b4, b5⟩ hk z hz
      have hzR1 : ‖z‖ < R1 := hz.trans_lt hρR1
      have hzR : z ∈ ball (0:ℂ) R := by simpa using hzR1.trans hR1R
      have hne : ∀ w, ‖w‖ = R1 → F k w ≠ F k z := fun w hw =>
        hk z (by simpa using hz) w (by simpa using hw)
      have hfin := b1.finite_roots hR1R hne
      rw [QQ, dif_pos hfin]
      refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
      have hw' : w ∈ roots R1 (F k) (F k z) := by simpa using hw
      have hwR : w ∈ ball (0:ℂ) R := by simpa using hw'.1.trans hR1R
      by_cases hwz : w = z
      · by_cases hD : fderiv ℝ (F k) z = 0
        · refine pow_ne_zero _ ?_
          rw [DQ, if_pos hwz]
          intro h1
          have h2 := cr_of_crit (b3 z hzR) hD
          refine b5 z hzR hD (ContinuousLinearMap.ext fun x => ?_)
          rw [decomp, h2, h1]; simp
        · have := (b1.mult_spec hR1R hw' hne).2.2 (by rw [hwz]; exact hD)
          rw [ex, this, if_pos hwz, Nat.sub_self, pow_zero]
          exact one_ne_zero
      · refine pow_ne_zero _ ?_
        rw [DQ, if_neg hwz]
        exact div_ne_zero (sub_ne_zero.2 fun h => hwz (b4 z hzR w hwR hw'.2.symm h).symm)
          (sub_ne_zero.2 (Ne.symm hwz))
    · intro z hz h0
      obtain ⟨h1, h2⟩ := hcirc z hz
      rw [h1] at h0
      have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact hρ0.ne hz
      rw [(mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hz0), zero_sub, norm_neg] at h2
      exact lt_irrefl _ h2
    · refine wind_leash (wind_const_pow hκ0 hρ0 M) ?_ ?_ fun t => ?_
      · have hc : ContinuousOn (QQ R1 f g) (sphere 0 ρ) := by
          intro x hx
          have hx' : ‖x‖ = ρ := by simpa using hx
          have H' := Fam.const (𝓝 x) hR1R P.hb hg1 hlin
          have hca : ContinuousAt (QQ R1 f g) x := H'.tendsto_QQ tendsto_id
            (by rw [hx']; exact hρR1) fun w hw => hsep x w (by rw [hx']; exact hρR) hw
          exact hca.continuousWithinAt
        exact hc.comp_continuous (continuous_const.add (continuous_ccwLoop ρ))
          fun t => by simp [norm_ccwLoop hρ0.le]
      · intro t; simp only [periodic_ccwLoop ρ t]
      · have hn' : ‖ccwLoop ρ t‖ = ρ := norm_ccwLoop hρ0.le t
        obtain ⟨h1, h2⟩ := hcirc _ hn'
        have hp : 0 < ‖ccwLoop ρ t ^ M‖ := by rw [norm_pow, hn']; positivity
        rw [zero_add, h1]
        have e : ccwLoop ρ t ^ M * κ (ccwLoop ρ t) - κ₀ * ccwLoop ρ t ^ M
          = ccwLoop ρ t ^ M * (κ (ccwLoop ρ t) - κ₀) := by ring
        rw [e, norm_mul, mul_comm κ₀, norm_mul]
        exact mul_lt_mul_of_pos_left h2 hp

end InjLim
end


section
namespace InjLim
open Metric Filter Topology
open scoped ContDiff NNReal

/-- what is used of the foliation chart, written in the target coordinates -/
private structure Ch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E → E →L[ℝ] E) (x₀ : E)
    (V : Set E) (Ξ : E → ℂ × ℂ) (T : Set (ℂ × ℂ)) (j Y : ℂ × ℂ → ℂ →L[ℝ] ℂ) (K : ℝ≥0) : Prop where
  hV : IsOpen V
  h0 : x₀ ∈ V
  hΞ : ContDiffOn ℝ ∞ Ξ V
  inj : Set.InjOn Ξ V
  dinj : ∀ x ∈ V, Function.Injective (fderiv ℝ Ξ x)
  Ξ0 : Ξ x₀ = 0
  hT : IsOpen T
  maps : Set.MapsTo Ξ V T
  hj : ContDiffOn ℝ ∞ j T
  sq : ∀ p ∈ T, ∀ x, j p (j p x) = -x
  anti : ∀ p ∈ T, ∀ x, Y p (j p x) = -(Complex.I * Y p x)
  near : ∀ p ∈ T, ∀ x, ‖j p x - Complex.I * x‖ ≤ 1/4 * ‖x‖
  j0 : ∀ x, j 0 x = Complex.I * x
  jL : LipschitzOnWith K j T
  YL : LipschitzOnWith K Y T
  eq : ∀ x ∈ V, ∀ a b : E, a + J x b = 0 →
    (fderiv ℝ Ξ x a).2 + j (Ξ x) (fderiv ℝ Ξ x b).2 = 0 ∧
    (fderiv ℝ Ξ x a).1 + Complex.I * (fderiv ℝ Ξ x b).1 + Y (Ξ x) (fderiv ℝ Ξ x b).2 = 0

private lemma exists_ch {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O) (x₀ : E) (hx₀ : x₀ ∈ O) :
    ∃ V Ξ T j Y K, Ch J x₀ V Ξ T j Y K := by
  obtain ⟨Φ, h0, hΦ0, hO, hΦ, hΞ, hD0, hleaf⟩ :=
    JHolomorphic.exists_foliation_chart hdim J O hJ x₀ hx₀
  obtain ⟨-, hJs, hJ2⟩ := hJ
  have hWo := Φ.open_source
  have hTo := Φ.open_target
  have dΦ : ∀ p ∈ Φ.source, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp =>
    ((hΦ.contDiffAt (hWo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dΞ : ∀ x ∈ Φ.target, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm x) x := fun x hx =>
    ((hΞ.contDiffAt (hTo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have i1 : ∀ p ∈ Φ.source, ∀ v, fderiv ℝ Φ.symm (Φ p) (fderiv ℝ Φ p v) = v := by
    intro p hp v
    have h1 := (dΞ _ (Φ.map_source hp)).comp p (dΦ p hp)
    have h2 : (Φ.symm ∘ Φ) =ᶠ[𝓝 p] id := by
      filter_upwards [hWo.mem_nhds hp] with y hy using Φ.left_inv hy
    have h3 := h1.unique ((hasFDerivAt_id p).congr_of_eventuallyEq h2)
    exact congrArg (fun L => L v) h3
  have i2 : ∀ x ∈ Φ.target, ∀ v, fderiv ℝ Φ (Φ.symm x) (fderiv ℝ Φ.symm x v) = v := by
    intro x hx v
    have h1 := (dΦ _ (Φ.map_target hx)).comp x (dΞ x hx)
    have h2 : (Φ ∘ Φ.symm) =ᶠ[𝓝 x] id := by
      filter_upwards [hTo.mem_nhds hx] with y hy using Φ.right_inv hy
    have h3 := h1.unique ((hasFDerivAt_id x).congr_of_eventuallyEq h2)
    exact congrArg (fun L => L v) h3
  set A : ℂ × ℂ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun p =>
    (fderiv ℝ Φ.symm (Φ p)).comp ((J (Φ p)).comp (fderiv ℝ Φ p)) with hA
  have hmaps : Set.MapsTo Φ Φ.source Φ.target := fun p hp => Φ.map_source hp
  have hAs : ContDiffOn ℝ ∞ A Φ.source :=
    ((hΞ.fderiv_of_isOpen hTo (by simp)).comp hΦ hmaps).clm_comp
      ((hJs.comp hΦ fun p hp => hO (hmaps hp)).clm_comp (hΦ.fderiv_of_isOpen hWo (by simp)))
  have hAv : ∀ p v, A p v = fderiv ℝ Φ.symm (Φ p) (J (Φ p) (fderiv ℝ Φ p v)) := fun _ _ => rfl
  have hA1 : ∀ p ∈ Φ.source, ∀ ζ, A p (ζ, 0) = (Complex.I * ζ, 0) := fun p hp ζ => by
    rw [hAv, ← hleaf p hp, i1 p hp]
  have hA2 : ∀ p ∈ Φ.source, ∀ v, A p (A p v) = -v := fun p hp v => by
    have hx := hmaps hp
    have h1 := i2 _ hx (J (Φ p) (fderiv ℝ Φ p v))
    rw [Φ.left_inv hp] at h1
    have h2 := congrArg (fun L => L (fderiv ℝ Φ p v)) (hJ2 _ (hO hx))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at h2
    rw [hAv, hAv, h1, h2, map_neg, i1 p hp]
  have hA0 : ∀ v, A 0 v = Complex.I • v := fun v => by
    rw [hAv, hΦ0, ← hD0]
    have := i1 0 h0 (Complex.I • v)
    rwa [hΦ0] at this
  set ir := ContinuousLinearMap.inr ℝ ℂ ℂ
  set j : ℂ × ℂ → ℂ →L[ℝ] ℂ := fun p => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((A p).comp ir) with hj
  set Y : ℂ × ℂ → ℂ →L[ℝ] ℂ := fun p => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((A p).comp ir) with hY
  have hjs : ContDiffOn ℝ ∞ j Φ.source :=
    contDiffOn_const.clm_comp (hAs.clm_comp contDiffOn_const)
  have hYs : ContDiffOn ℝ ∞ Y Φ.source :=
    contDiffOn_const.clm_comp (hAs.clm_comp contDiffOn_const)
  have hblock : ∀ p ∈ Φ.source, ∀ ξ η, A p (ξ, η) = (Complex.I * ξ + Y p η, j p η) := by
    intro p hp ξ η
    have h1 : ((ξ, η) : ℂ × ℂ) = (ξ, 0) + (0, η) := by simp
    rw [h1, map_add, hA1 p hp]
    ext1
    · rfl
    · change (0:ℂ) + _ = _; rw [zero_add]; rfl
  have hrel : ∀ p ∈ Φ.source, ∀ x, j p (j p x) = -x ∧ Y p (j p x) = -(Complex.I * Y p x) := by
    intro p hp x
    have h1 := hA2 p hp (0, x)
    rw [hblock p hp, hblock p hp] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [Prod.fst_neg, Prod.snd_neg, neg_zero, mul_zero, zero_add] at h2 h3
    exact ⟨h3, by linear_combination h2⟩
  have hj0 : ∀ x, j 0 x = Complex.I * x := fun x => by
    change (A 0 (0, x)).2 = _
    rw [hA0]; rfl
  have hjc := hjs.contDiffAt (hWo.mem_nhds h0)
  have hYc := hYs.contDiffAt (hWo.mem_nhds h0)
  obtain ⟨K1, t1, ht1, L1⟩ := (hjc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨K2, t2, ht2, L2⟩ := (hYc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have hnear : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖j p - j 0‖ < 1/4 := by
    have h1 := (hjc.continuousAt.tendsto.sub_const (j 0)).norm
    rw [sub_self, norm_zero] at h1
    exact h1.eventually_lt_const (by norm_num)
  have e1 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ∈ Φ.source := hWo.mem_nhds h0
  have e2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ∈ t1 := ht1
  have e3 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ∈ t2 := ht2
  obtain ⟨s, hs, H⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (hnear.and (e2.and e3)))
  have hx0t : x₀ ∈ Φ.target := hΦ0 ▸ hmaps h0
  have hΞ0 : Φ.symm x₀ = 0 := by rw [← hΦ0, Φ.left_inv h0]
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' ball 0 s, Φ.symm, ball 0 s, j, Y, max K1 K2, ?_⟩
  exact
    { hV := hΞ.continuousOn.isOpen_inter_preimage hTo isOpen_ball
      h0 := ⟨hx0t, by rw [Set.mem_preimage, hΞ0]; exact mem_ball_self hs⟩
      hΞ := hΞ.mono Set.inter_subset_left
      inj := Φ.symm.injOn.mono Set.inter_subset_left
      dinj := fun x hx a b hab => by rw [← i2 x hx.1 a, hab, i2 x hx.1 b]
      Ξ0 := hΞ0
      hT := isOpen_ball
      maps := fun x hx => hx.2
      hj := hjs.mono fun p hp => (H p hp).1
      sq := fun p hp x => (hrel p (H p hp).1 x).1
      anti := fun p hp x => (hrel p (H p hp).1 x).2
      near := fun p hp x => by
        rw [← hj0 x]
        refine ((j p - j 0).le_opNorm x).trans ?_
        gcongr
        exact (H p hp).2.1.le
      j0 := hj0
      jL := (L1.mono fun p hp => (H p hp).2.2.1).weaken (le_max_left _ _)
      YL := (L2.mono fun p hp => (H p hp).2.2.2).weaken (le_max_right _ _)
      eq := fun x hx a b hab => by
        have hp := Φ.map_target hx.1
        have h1 : A (Φ.symm x) (fderiv ℝ Φ.symm x b) = fderiv ℝ Φ.symm x (J x b) := by
          rw [hAv, i2 x hx.1, Φ.right_inv hx.1]
        have h2 : fderiv ℝ Φ.symm x a + A (Φ.symm x) (fderiv ℝ Φ.symm x b) = 0 := by
          rw [h1, ← map_add, hab, map_zero]
        rw [show fderiv ℝ Φ.symm x b = ((fderiv ℝ Φ.symm x b).1, (fderiv ℝ Φ.symm x b).2) from rfl,
          hblock _ hp] at h2
        have h3 := congrArg Prod.fst h2
        have h4 := congrArg Prod.snd h2
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h3 h4
        exact ⟨h4, by linear_combination h3⟩ }

end InjLim
end


section
namespace InjLim
open Metric Filter Topology
open scoped ContDiff NNReal

private lemma joint_of_unif {F : Type*} [NormedAddCommGroup F] {u : ℕ → ℂ → F} {v : ℂ → F} {U : Set ℂ}
    (hU : IsOpen U) (hv : ContinuousOn v U)
    (h : ∀ K ⊆ U, IsCompact K → ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, ‖u k x - v x‖ < ε)
    {x : ℂ} (hx : x ∈ U) : Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  have hK : closedBall x (ε/2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have h1 := h _ hK (isCompact_closedBall _ _) (δ/2) (half_pos hδ)
  have h2 : ∀ᶠ y in 𝓝 x, dist (v y) (v x) < δ/2 :=
    (hv.continuousAt (hU.mem_nhds hx)).eventually (ball_mem_nhds _ (half_pos hδ))
  have h3 : ∀ᶠ y in 𝓝 x, y ∈ closedBall x (ε/2) := closedBall_mem_nhds _ (half_pos hε)
  filter_upwards [h1.prod_mk (h2.and h3)] with p ⟨a1, a2, a3⟩
  have a4 := a1 p.2 a3
  rw [← dist_eq_norm] at a4
  linarith [dist_triangle (u p.1 p.2) (v p.2) (v x)]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → E →L[ℝ] E} {x₀ : E}
  {V : Set E} {Ξ : E → ℂ × ℂ} {T : Set (ℂ × ℂ)} {j Y : ℂ × ℂ → ℂ →L[ℝ] ℂ} {K : ℝ≥0}

/-- a `J`-holomorphic map read in the chart -/
private lemma Ch.curve (C : Ch J x₀ V Ξ T j Y K) {R : ℝ} {w : ℂ → E} (hw : ContDiffOn ℝ ∞ w (ball 0 R))
    (hV : ∀ z ∈ ball (0:ℂ) R, w z ∈ V)
    (hJ : ∀ z ∈ ball (0:ℂ) R, fderiv ℝ w z 1 + J (w z) (fderiv ℝ w z Complex.I) = 0) :
    Belt R (fun z => (Ξ (w z)).2) (fun z => j (Ξ (w z))) ∧
    ContDiffOn ℝ ∞ (fun z => (Ξ (w z)).1) (ball 0 R) ∧
    (∀ z ∈ ball (0:ℂ) R,
      fderiv ℝ (fun z => (Ξ (w z)).2) z = (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ Ξ (w z)).comp (fderiv ℝ w z)) ∧
      fderiv ℝ (fun z => (Ξ (w z)).1) z = (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        ((fderiv ℝ Ξ (w z)).comp (fderiv ℝ w z))) ∧
    ∀ z ∈ ball (0:ℂ) R, fderiv ℝ (fun z => (Ξ (w z)).1) z 1
      + Complex.I * fderiv ℝ (fun z => (Ξ (w z)).1) z Complex.I
      + Y (Ξ (w z)) (fderiv ℝ (fun z => (Ξ (w z)).2) z Complex.I) = 0 := by
  have hc : ContDiffOn ℝ ∞ (fun z => Ξ (w z)) (ball 0 R) := C.hΞ.comp hw hV
  have hd : ∀ z ∈ ball (0:ℂ) R, HasFDerivAt (fun z => Ξ (w z)) ((fderiv ℝ Ξ (w z)).comp (fderiv ℝ w z)) z :=
    fun z hz => (((C.hΞ.contDiffAt (C.hV.mem_nhds (hV z hz))).differentiableAt (by simp)).hasFDerivAt).comp z
      ((hw.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hD : ∀ z ∈ ball (0:ℂ) R,
      fderiv ℝ (fun z => (Ξ (w z)).2) z = (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        ((fderiv ℝ Ξ (w z)).comp (fderiv ℝ w z)) ∧
      fderiv ℝ (fun z => (Ξ (w z)).1) z = (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        ((fderiv ℝ Ξ (w z)).comp (fderiv ℝ w z)) := fun z hz =>
    ⟨((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp z (hd z hz)).fderiv,
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z (hd z hz)).fderiv⟩
  have hT : ∀ z ∈ ball (0:ℂ) R, Ξ (w z) ∈ T := fun z hz => C.maps (hV z hz)
  refine ⟨⟨contDiff_snd.comp_contDiffOn hc, C.hj.comp hc hT, fun z hz => C.sq _ (hT z hz),
    fun z hz => C.near _ (hT z hz), fun z hz => ?_⟩, contDiff_fst.comp_contDiffOn hc, hD,
    fun z hz => ?_⟩
  · rw [(hD z hz).1]; exact (C.eq _ (hV z hz) _ _ (hJ z hz)).1
  · rw [(hD z hz).1, (hD z hz).2]; exact (C.eq _ (hV z hz) _ _ (hJ z hz)).2

private lemma Ch.contradiction (C : Ch J x₀ V Ξ T j Y K) {R₀ : ℝ} (hR₀ : 0 < R₀) {u : ℕ → ℂ → E} {v : ℂ → E}
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (ball 0 R₀))
    (huJ : ∀ k, ∀ z ∈ ball (0:ℂ) R₀, fderiv ℝ (u k) z 1 + J (u k z) (fderiv ℝ (u k) z Complex.I) = 0)
    (huinj : ∀ k, Set.InjOn (u k) (ball 0 R₀))
    (huimm : ∀ k, ∀ z ∈ ball (0:ℂ) R₀, Function.Injective (fderiv ℝ (u k) z))
    (hv : ContDiffOn ℝ ∞ v (ball 0 R₀))
    (hvJ : ∀ z ∈ ball (0:ℂ) R₀, fderiv ℝ v z 1 + J (v z) (fderiv ℝ v z Complex.I) = 0)
    (hvinj : Set.InjOn v (ball 0 R₀)) (hv0 : v 0 = x₀) (hdv : fderiv ℝ v 0 = 0)
    (c0 : ∀ x ∈ ball (0:ℂ) R₀, Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)))
    (c1 : ∀ x ∈ ball (0:ℂ) R₀,
      Tendsto (fun p : ℕ × ℂ => fderiv ℝ (u p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ v x))) :
    False := by
  have h00 : (0:ℂ) ∈ ball (0:ℂ) R₀ := mem_ball_self hR₀
  have hvV : ∀ᶠ z in 𝓝 (0:ℂ), v z ∈ V :=
    (hv.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)).eventually
      (C.hV.mem_nhds (by rw [hv0]; exact C.h0))
  obtain ⟨R', hR', H⟩ := Metric.eventually_nhds_iff_ball.1 (hvV.and (isOpen_ball.mem_nhds h00))
  set R := R' / 2 with hRdef
  have hR : 0 < R := half_pos hR'
  have hcl : closedBall (0:ℂ) R ⊆ ball 0 R' := closedBall_subset_ball (half_lt_self hR')
  have hbb : ball (0:ℂ) R ⊆ ball 0 R' := ball_subset_closedBall.trans hcl
  have hsub : ball (0:ℂ) R ⊆ ball 0 R₀ := fun z hz => (H z (hbb hz)).2
  have hvV' : ∀ z ∈ ball (0:ℂ) R, v z ∈ V := fun z hz => (H z (hbb hz)).1
  have huV : ∀ᶠ k in atTop, ∀ z ∈ closedBall (0:ℂ) R, u k z ∈ V :=
    cpt_ev (isCompact_closedBall _ _) (P := fun k z => u k z ∈ V) fun x hx =>
      (c0 x (H x (hcl hx)).2).eventually (C.hV.mem_nhds (H x (hcl hx)).1)
  obtain ⟨b1, b2, b3, b4⟩ := C.curve (hv.mono hsub) hvV' fun z hz => hvJ z (hsub hz)
  have h0R : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  have hΞv0 : Ξ (v 0) = 0 := by rw [hv0, C.Ξ0]
  have hdiff : ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, (Ξ (v z)).2 = (Ξ (v w)).2 →
      ‖Ξ (v z) - Ξ (v w)‖ = ‖(Ξ (v z)).1 - (Ξ (v w)).1‖ := by
    intro z _ w _ h
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, h, sub_self, norm_zero]
    exact max_eq_left (norm_nonneg _)
  have hlip : ∀ {L : ℂ × ℂ → ℂ →L[ℝ] ℂ}, LipschitzOnWith K L T →
      ∀ z ∈ ball (0:ℂ) R, ∀ w ∈ ball (0:ℂ) R, (Ξ (v z)).2 = (Ξ (v w)).2 → ∀ x,
      ‖L (Ξ (v z)) x - L (Ξ (v w)) x‖ ≤ K * ‖(Ξ (v z)).1 - (Ξ (v w)).1‖ * ‖x‖ := by
    intro L hL z hz w hw h x
    have h1 := hL.norm_sub_le (C.maps (hvV' z hz)) (C.maps (hvV' w hw))
    rw [hdiff z hz w hw h] at h1
    refine ((L (Ξ (v z)) - L (Ξ (v w))).le_opNorm x).trans ?_
    gcongr
  have P : Pair R (fun z => (Ξ (v z)).2) (fun z => (Ξ (v z)).1) (fun z => j (Ξ (v z)))
      (fun z => Y (Ξ (v z))) K :=
    { hb := b1, hg := b2, heq := b4
      hνμ := fun z hz x => C.anti _ (C.maps (hvV' z hz)) x
      hK := K.coe_nonneg
      hμL := hlip C.jL, hνL := hlip C.YL
      inj := fun z hz w hw h1 h2 => hvinj (hsub hz) (hsub hw)
        (C.inj (hvV' z hz) (hvV' w hw) (Prod.ext h2 h1)) }
  have hΞc : ∀ x ∈ V, ContinuousAt Ξ x := fun x hx => C.hΞ.continuousOn.continuousAt (C.hV.mem_nhds hx)
  have hΞc' : ∀ x ∈ V, ContinuousAt (fderiv ℝ Ξ) x := fun x hx =>
    (C.hΞ.continuousOn_fderiv_of_isOpen C.hV (by simp)).continuousAt (C.hV.mem_nhds hx)
  refine planar hR P (fun x => ?_) ?_ ?_ ?_ ?_ (F := fun k z => (Ξ (u k z)).2)
    (G := fun k z => (Ξ (u k z)).1) (μs := fun k z => j (Ξ (u k z)))
    (νs := fun k z => Y (Ξ (u k z))) ?_ ?_ ?_ ?_
  · simp only [hΞv0]; exact C.j0 x
  · simp only [hΞv0]; rfl
  · simp only [hΞv0]; rfl
  · rw [(b3 0 h0R).1, hdv]; simp
  · rw [(b3 0 h0R).2, hdv]; simp
  · filter_upwards [huV] with k hk
    have hk' : ∀ z ∈ ball (0:ℂ) R, u k z ∈ V := fun z hz => hk z (ball_subset_closedBall hz)
    obtain ⟨a1, a2, a3, a4⟩ := C.curve ((hu k).mono hsub) hk' fun z hz => huJ k z (hsub hz)
    refine ⟨a1, a2.of_le (by simp), a4, fun z hz w hw h1 h2 => huinj k (hsub hz) (hsub hw)
      (C.inj (hk' z hz) (hk' w hw) (Prod.ext h2 h1)), fun z hz h1 h2 => ?_⟩
    rw [(a3 z hz).1] at h1
    rw [(a3 z hz).2] at h2
    have h3 : fderiv ℝ Ξ (u k z) (fderiv ℝ (u k) z 1) = 0 :=
      Prod.ext (congrArg (fun L => L 1) h2) (congrArg (fun L => L 1) h1)
    have h4 := C.dinj _ (hk' z hz) (h3.trans (map_zero _).symm)
    exact one_ne_zero (huimm k z (hsub hz) (h4.trans (map_zero _).symm))
  · intro x hx
    exact (continuous_snd.tendsto _).comp ((hΞc _ (hvV' x hx)).tendsto.comp (c0 x (hsub hx)))
  · intro x hx
    exact (continuous_fst.tendsto _).comp ((hΞc _ (hvV' x hx)).tendsto.comp (c0 x (hsub hx)))
  · intro x hx
    rw [(b3 x hx).2]
    have h1 := (hΞc' _ (hvV' x hx)).tendsto.comp (c0 x (hsub hx))
    have h2 : Tendsto (fun p : ℕ × ℂ => (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        ((fderiv ℝ Ξ (u p.1 p.2)).comp (fderiv ℝ (u p.1) p.2))) (atTop ×ˢ 𝓝 x)
        (𝓝 ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ Ξ (v x)).comp (fderiv ℝ v x)))) :=
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).postcomp ℂ).continuous.continuousAt.tendsto.comp
        (((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := ℂ) (F := E) (G := ℂ × ℂ)).continuous.tendsto
          (fderiv ℝ Ξ (v x), fderiv ℝ v x)).comp (h1.prodMk_nhds (c1 x (hsub hx))))
    refine h2.congr' ?_
    have h3 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 x, p.2 ∈ ball (0:ℂ) R :=
      tendsto_snd.eventually (isOpen_ball.mem_nhds hx)
    filter_upwards [tendsto_fst.eventually huV, h3] with p hk hz
    exact ((C.curve ((hu p.1).mono hsub) (fun z hz => hk z (ball_subset_closedBall hz))
      fun z hz => huJ p.1 z (hsub hz)).2.2.1 p.2 hz).2.symm

end
end InjLim
end


open JHolomorphic Metric Filter Topology
open scoped ContDiff in
private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (ball z₀ r) ∧ Set.MapsTo (u k) (ball z₀ r) O ∧
      IsJHolomorphicOn J (ball z₀ r) (u k))
    (huinj : ∀ k, Set.InjOn (u k) (ball z₀ r))
    (huimm : ∀ k, ∀ z ∈ ball z₀ r, Function.Injective (fderiv ℝ (u k) z))
    (hv : ContDiffOn ℝ ∞ v (ball z₀ r) ∧ Set.MapsTo v (ball z₀ r) O ∧
      IsJHolomorphicOn J (ball z₀ r) v)
    (hconv : TendstoCInftyLocOn u v (ball z₀ r)) (hvinj : Set.InjOn v (ball z₀ r)) :
    Function.Injective (fderiv ℝ v z₀) := by
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hdv : fderiv ℝ v z₀ ≠ 0 := by
    intro hdv
    obtain ⟨V, Ξ, T, j, Y, K, C⟩ := InjLim.exists_ch hdim J O hJ (v z₀) (hv.2.1 hz₀)
    have hsh : ∀ z ∈ ball (0:ℂ) r, z₀ + z ∈ ball z₀ r := fun z hz => by simpa using hz
    have hsm : ContDiff ℝ ∞ fun z : ℂ => z₀ + z := contDiff_const.add contDiff_id
    have hc0 : ∀ L ⊆ ball z₀ r, IsCompact L → ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ L, ‖u k x - v x‖ < ε := by
      intro L hL hLc ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv L hL hLc 0) ε hε] with k hk x hx
      have h1 := hk x hx
      rw [dist_comm, dist_eq_norm] at h1
      have h2 := (iteratedFDeriv ℝ 0 (u k) x - iteratedFDeriv ℝ 0 v x).le_opNorm (fun _ => (0:ℂ))
      simp only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h2
      exact h2.trans_lt h1
    have hc1 : ∀ L ⊆ ball z₀ r, IsCompact L → ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ L,
        ‖fderiv ℝ (u k) x - fderiv ℝ v x‖ < ε := by
      intro L hL hLc ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv L hL hLc 1) ε hε] with k hk x hx
      have h1 := hk x hx
      rw [dist_comm, dist_eq_norm] at h1
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_) h1
      have h2 := (iteratedFDeriv ℝ 1 (u k) x - iteratedFDeriv ℝ 1 v x).le_opNorm (fun _ => y)
      simpa [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_one_apply] using h2
    have hadd : ∀ x : ℂ, Tendsto (fun p : ℕ × ℂ => (p.1, z₀ + p.2)) (atTop ×ˢ 𝓝 x)
        (atTop ×ˢ 𝓝 (z₀ + x)) := fun x =>
      tendsto_fst.prodMk (((continuous_const.add continuous_id).tendsto x).comp tendsto_snd)
    refine C.contradiction hr (u := fun k z => u k (z₀ + z)) (v := fun z => v (z₀ + z))
      (fun k => (hu k).1.comp hsm.contDiffOn hsh) (fun k z hz => ?_)
      (fun k a ha b hb h => add_left_cancel (huinj k (hsh a ha) (hsh b hb) h)) (fun k z hz => ?_)
      (hv.1.comp hsm.contDiffOn hsh) (fun z hz => ?_)
      (fun a ha b hb h => add_left_cancel (hvinj (hsh a ha) (hsh b hb) h)) (by simp) ?_ ?_ ?_
    · rw [fderiv_comp_add_left]; exact ((hu k).2.2 _ (hsh z hz)).2
    · rw [fderiv_comp_add_left]; exact huimm k _ (hsh z hz)
    · rw [fderiv_comp_add_left]; exact (hv.2.2 _ (hsh z hz)).2
    · rw [fderiv_comp_add_left, add_zero]; exact hdv
    · intro x hx
      exact (InjLim.joint_of_unif isOpen_ball hv.1.continuousOn hc0 (hsh x hx)).comp (hadd x)
    · intro x hx
      simp only [fderiv_comp_add_left]
      exact (InjLim.joint_of_unif isOpen_ball
        (hv.1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)) hc1 (hsh x hx)).comp (hadd x)
  -- a nonzero complex-linear map on a complex line is injective
  set L := fderiv ℝ v z₀ with hL
  set A := J (v z₀) with hA
  have hA2 : ∀ y, A (A y) = -y := fun y => by
    simpa using congrArg (fun M => M y) (hJ.2.2 _ (hv.2.1 hz₀))
  have hcr : L 1 + A (L Complex.I) = 0 := (hv.2.2 z₀ hz₀).2
  have hLI : L Complex.I = A (L 1) := by
    have h1 : L 1 = -A (L Complex.I) := eq_neg_of_add_eq_zero_left hcr
    rw [h1, map_neg, hA2, neg_neg]
  have hdec : ∀ z : ℂ, L z = z.re • L 1 + z.im • A (L 1) := fun z => by
    have : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.re_add_im]
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, hLI]
  have hL1 : L 1 ≠ 0 := fun h => hdv (ContinuousLinearMap.ext fun z => by
    rw [hdec, h, map_zero, smul_zero, smul_zero, add_zero]; rfl)
  refine (injective_iff_map_eq_zero L).2 fun z hz => ?_
  rw [hdec] at hz
  have h1 : z.re • A (L 1) - z.im • L 1 = 0 := by
    have := congrArg A hz
    rw [map_add, map_smul, map_smul, hA2, map_zero, smul_neg] at this
    rwa [sub_eq_add_neg]
  have h2 : (z.re ^ 2 + z.im ^ 2) • L 1 = 0 := by
    have : (z.re ^ 2 + z.im ^ 2) • L 1 = z.re • (z.re • L 1 + z.im • A (L 1))
      - z.im • (z.re • A (L 1) - z.im • L 1) := by module
    rw [this, hz, h1, smul_zero, smul_zero, sub_zero]
  have h3 := (smul_eq_zero.1 h2).resolve_right hL1
  apply Complex.ext
  · simp only [Complex.zero_re]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · simp only [Complex.zero_im]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

end

namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

/-- Injective limits of embedded pseudoholomorphic disks are immersed (dimension four). -/
theorem injective_fderiv_of_tendstoCInftyLocOn_of_injOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (ball z₀ r) ∧ Set.MapsTo (u k) (ball z₀ r) O ∧
      IsJHolomorphicOn J (ball z₀ r) (u k))
    (huinj : ∀ k, Set.InjOn (u k) (ball z₀ r))
    (huimm : ∀ k, ∀ z ∈ ball z₀ r, Function.Injective (fderiv ℝ (u k) z))
    (hv : ContDiffOn ℝ ∞ v (ball z₀ r) ∧ Set.MapsTo v (ball z₀ r) O ∧
      IsJHolomorphicOn J (ball z₀ r) v)
    (hconv : TendstoCInftyLocOn u v (ball z₀ r)) (hvinj : Set.InjOn v (ball z₀ r)) :
    Function.Injective (fderiv ℝ v z₀) := by
  first
  | exact _root_.solution hdim J O hJ z₀ r hr u v hu huinj huimm hv hconv hvinj
  | (apply _root_.solution <;> assumption)

end JHolomorphic
