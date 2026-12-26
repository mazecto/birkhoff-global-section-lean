import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_lipschitz_near_compact
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

namespace CJE

/-- The projection to the contact plane. -/
private noncomputable def W (H : V 1 → ℝ) (y : V 1) : V 1 →L[ℝ] V 1 :=
  Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y - Jtilde H (fun _ => 0) y

private lemma ne_zero_of_mem {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx; simp at this

private lemma scale_of_mem {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    scaleToS H x = 1 := by
  have hx0 := ne_zero_of_mem hH hx
  obtain ⟨r, -, hu⟩ := hH.2.1 x hx0
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨1, one_pos, by rw [one_smul]; exact hx⟩
  unfold scaleToS
  rw [dif_pos hex, hu _ (Classical.choose_spec hex), hu 1 ⟨one_pos, by rw [one_smul]; exact hx⟩]

private lemma proj_of_mem {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    proj H x = x := by unfold proj; rw [scale_of_mem hH hx, one_smul]

private lemma W_contDiffOn {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) : ContDiffOn ℝ ∞ (W H) {y | y ≠ 0} :=
  (contDiffOn_jtilde_of_contDiff H hH _ contDiff_const).sub (contDiffOn_jtilde_of_contDiff H hH _ contDiff_const)

private lemma W_reeb {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : x ∈ energySurface H) :
    W H x (reeb H x) = 0 := by
  have hx0 := ne_zero_of_mem hH hx
  have h1 := (jtilde_apply_radial_reeb_xi H hH (fun _ => ContinuousLinearMap.id ℝ (V 1)) x hx0).2.1
  have h2 := (jtilde_apply_radial_reeb_xi H hH (fun _ => 0) x hx0).2.1
  rw [scale_of_mem hH hx, inv_one, one_smul, proj_of_mem hH hx] at h1 h2
  unfold W
  rw [ContinuousLinearMap.sub_apply, h1, h2, sub_self]

/-- The contact component of the derivative of `proj`. -/
private noncomputable def La (H : V 1 → ℝ) (y : V 1) : V 1 →L[ℝ] V 1 := (W H (proj H y)).comp (fderiv ℝ (proj H) y)

private lemma La_contDiffOn {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) : ContDiffOn ℝ ∞ (La H) {y | y ≠ 0} := by
  intro y hy
  have hp := (contDiffAt_aCoord_proj H hH y hy).2
  have h0 : proj H y ≠ 0 := ne_zero_of_mem hH (proj_mem_energySurface H hH y hy)
  have hW : ContDiffAt ℝ ∞ (W H) (proj H y) := (W_contDiffOn hH).contDiffAt (isOpen_ne.mem_nhds h0)
  exact ((hW.comp y hp).clm_comp (hp.fderiv_right (m := ∞) (by simp))).contDiffWithinAt

private lemma La_reeb {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (τ : ℝ) :
    La H (P.x τ) (reeb H (P.x τ)) = 0 := by
  have hx := P.mem τ
  have hx0 := ne_zero_of_mem hH hx
  have hd := ((contDiffAt_aCoord_proj H hH _ hx0).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ (P.hasDerivAt τ)
  have he : (proj H ∘ P.x) = P.x := funext fun τ => proj_of_mem hH (P.mem τ)
  rw [he] at hd
  have := hd.unique (P.hasDerivAt τ)
  unfold La
  rw [ContinuousLinearMap.comp_apply, this, proj_of_mem hH hx, W_reeb hH hx]

private lemma bdd_per {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) (hf : Continuous f) (hp : Function.Periodic f 1) :
    ∃ K, 0 ≤ K ∧ ∀ t, ‖f t‖ ≤ K := by
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1 (hp.compact_of_continuous one_ne_zero hf).isBounded
  exact ⟨K, (norm_nonneg _).trans (hK _ ⟨0, rfl⟩), fun t => hK _ ⟨t, rfl⟩⟩

set_option maxHeartbeats 1000000 in
private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (u : ℂ → V 1) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u e P ε μ v) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ (t : ℝ) (a : ℝ × ℝ),
      ‖W H (endW H u e (s, t)) (fderiv ℝ (endW H u e) (s, t) a)‖ ≤ C * Real.exp (ε * μ * s) * ‖a‖ := by
  obtain ⟨hev, hεμ, c, τ, r, s₀, hτ, hr, hform⟩ := hv
  have hT := P.T_pos
  obtain ⟨M, hM0, hMv⟩ := bdd_per v hev.1.1.continuous hev.1.2.1
  have hdv : Function.Periodic (deriv v) 1 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g x) (funext fun y => hev.1.2.1 y)
  obtain ⟨M', hM'0, hMv'⟩ := bdd_per (deriv v) (hev.1.1.continuous_deriv (by simp)) hdv
  obtain ⟨⟨sr, hrs⟩, hr'⟩ := hr
  obtain ⟨⟨sτ, hτs⟩, hτ'⟩ := hτ
  obtain ⟨s₁, hs₁⟩ := hr' 0 1 one_pos
  obtain ⟨s₂, hs₂⟩ := hr' 1 1 one_pos
  obtain ⟨s₃, hs₃⟩ := hτ' 1 1 one_pos
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  obtain ⟨δ₀, hδ₀, D, hD, hK⟩ := exists_lipschitz_near_compact hO ((La_contDiffOn hH).of_le (by exact_mod_cast le_top))
    (isCompact_energySurface H hH) (fun x hx => ne_zero_of_mem hH hx)
  have hlim : Tendsto (fun s : ℝ => Real.exp (ε * μ * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hεμ)
  obtain ⟨s₄, hs₄⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (δ₀ / (M + 1)) (by positivity))
  -- the Reeb field along the orbit is bounded
  obtain ⟨Rb, hRb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P.T)).exists_bound_of_continuousOn
    (((ReebOrbit.contDiff_x H hH P).continuous_deriv (by simp)).continuousOn)
  have hRb' : ∀ τ, ‖reeb H (P.x τ)‖ ≤ Rb := by
    intro τ
    obtain ⟨y, hy, hyt⟩ := Function.Periodic.exists_mem_Ico P.periodic hT τ 0
    rw [hyt]
    have := hRb y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [(P.hasDerivAt y).deriv] at this
  have hRb0 : 0 ≤ Rb := (norm_nonneg _).trans (hRb' 0)
  set Kh := |ε * μ| * (M + 1) + (M' * (|ε * P.T| + 1) / P.T + 1) with hKh
  have hKh0 : 0 ≤ Kh := by positivity
  refine ⟨D * (M + 1) * ((|ε * P.T| + 1) * Rb) + D * Kh,
    max (max (s₀ + 1) (max s₁ s₂)) (max (max s₃ s₄) (max (sr + 1) (sτ + 1))), by positivity, fun s hs t a => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hs
  obtain ⟨⟨k0, k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩ := hs
  set E := Real.exp (ε * μ * s) with hE
  have hEp : 0 < E := Real.exp_pos _
  -- derivatives of `τ` and `r`
  have hOr : (Ioi sr ×ˢ (univ : Set ℝ)) ∈ 𝓝 (s, t) := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by simp; linarith, mem_univ _⟩
  have hOτ : (Ioi sτ ×ˢ (univ : Set ℝ)) ∈ 𝓝 (s, t) := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by simp; linarith, mem_univ _⟩
  have hrd := ((hrs.contDiffAt hOr).differentiableAt (by simp)).hasFDerivAt
  have hτd0 := ((hτs.contDiffAt hOτ).differentiableAt (by simp)).hasFDerivAt
  set r' := fderiv ℝ r (s, t) with hr'd
  set θ := fderiv ℝ (fun p : ℝ × ℝ => τ p - ε * P.T * p.2 - c) (s, t) with hθ
  have hr'n : ‖r'‖ ≤ 1 := by have := hs₂ s k2 t; rwa [norm_iteratedFDeriv_one] at this
  have hθn : ‖θ‖ ≤ 1 := by have := hs₃ s k3 t; rwa [norm_iteratedFDeriv_one] at this
  have hrn : ‖r (s, t)‖ ≤ 1 := by have := hs₁ s k1 t; rwa [norm_iteratedFDeriv_zero] at this
  set τ' : ℝ × ℝ →L[ℝ] ℝ := θ + (ε * P.T) • ContinuousLinearMap.snd ℝ ℝ ℝ with hτ'
  have hτd : HasFDerivAt τ τ' (s, t) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ε * P.T * p.2 + c) ((ε * P.T) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (ε * P.T)).add_const c
    have h2 := hτd0.add h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]; ring
  have hτn : ∀ a, |τ' a| ≤ (|ε * P.T| + 1) * ‖a‖ := by
    intro a
    have e1 : τ' a = θ a + ε * P.T * a.2 := by simp [hτ']
    rw [e1]
    have e2 : |θ a| ≤ 1 * ‖a‖ := (θ.le_opNorm a).trans (by gcongr)
    have e3 : |ε * P.T * a.2| ≤ |ε * P.T| * ‖a‖ := by rw [abs_mul]; gcongr; exact norm_snd_le a
    exact (abs_add_le _ _).trans (by linarith)
  -- the perturbation
  set k : ℝ × ℝ → V 1 := fun p => v (τ p / P.T) + r p with hk
  set k' : ℝ × ℝ →L[ℝ] V 1 := (τ' : ℝ × ℝ →L[ℝ] ℝ).smulRight ((P.T)⁻¹ • deriv v (τ (s, t) / P.T)) + r' with hk'
  have hkd : HasFDerivAt k k' (s, t) := by
    have h1 : HasDerivAt v (deriv v (τ (s, t) / P.T)) (τ (s, t) / P.T) := (hev.1.1.differentiable (by simp) _).hasDerivAt
    have h2 : HasFDerivAt (fun p => τ p / P.T) ((P.T)⁻¹ • τ') (s, t) := by
      have := hτd.const_mul (P.T)⁻¹
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      simp only [div_eq_inv_mul]
    have h3' : HasFDerivAt (fun p => v (τ p / P.T)) _ (s, t) :=
      HasFDerivAt.comp (g := v) (f := fun p => τ p / P.T) (s, t) h1.hasFDerivAt h2
    have h3 : HasFDerivAt k _ (s, t) := h3'.add hrd
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun a => ?_
    simp [hk', smul_smul, mul_comm]
  have hEd : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (ε * μ * p.1)) (E • ((ε * μ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, t) := by
    refine (HasFDerivAt.exp (f := fun p : ℝ × ℝ => ε * μ * p.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (ε * μ))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun a => ?_
    simp [hE]
  set h : ℝ × ℝ → V 1 := fun p => Real.exp (ε * μ * p.1) • k p with hh
  have hhd : HasFDerivAt h _ (s, t) := hEd.smul hkd
  have hkn : ‖k (s, t)‖ ≤ M + 1 := (norm_add_le _ _).trans (add_le_add (hMv _) hrn)
  have hhn : ‖h (s, t)‖ ≤ E * (M + 1) := by
    rw [hh]; simp only
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
  have hhδ : ‖h (s, t)‖ ≤ δ₀ := by
    have h2 := (hs₄ s k4).le
    calc ‖h (s, t)‖ ≤ E * (M + 1) := hhn
      _ ≤ δ₀ / (M + 1) * (M + 1) := by gcongr
      _ = δ₀ := div_mul_cancel₀ _ (by positivity)
  set h' := E • k' + (E • ((ε * μ) • ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight (k (s, t)) with hh'
  have hh'n : ‖h' a‖ ≤ E * Kh * ‖a‖ := by
    have e1 : h' a = E • ((τ' a * (P.T)⁻¹) • deriv v (τ (s, t) / P.T) + r' a + (ε * μ * a.1) • k (s, t)) := by
      simp only [hh', hk', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul, smul_smul, smul_add]
      congr 2; ring
    rw [e1, norm_smul, Real.norm_of_nonneg hEp.le, mul_assoc E Kh ‖a‖]
    refine mul_le_mul_of_nonneg_left ?_ hEp.le
    have f1 : ‖(τ' a * (P.T)⁻¹) • deriv v (τ (s, t) / P.T)‖ ≤ (|ε * P.T| + 1) * ‖a‖ * (P.T)⁻¹ * M' := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_pos.2 hT).le]
      gcongr
      · exact hτn a
      · exact hMv' _
    have f2 : ‖r' a‖ ≤ 1 * ‖a‖ := (r'.le_opNorm a).trans (by gcongr)
    have f3 : ‖(ε * μ * a.1) • k (s, t)‖ ≤ |ε * μ| * ‖a‖ * (M + 1) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      gcongr
      exact norm_fst_le a
    have := norm_add₃_le (a := (τ' a * (P.T)⁻¹) • deriv v (τ (s, t) / P.T)) (b := r' a) (c := (ε * μ * a.1) • k (s, t))
    have f4 : (|ε * P.T| + 1) * ‖a‖ * (P.T)⁻¹ * M' + 1 * ‖a‖ + |ε * μ| * ‖a‖ * (M + 1) = Kh * ‖a‖ := by
      rw [hKh]; field_simp; ring
    rw [← f4]
    exact this.trans (add_le_add (add_le_add f1 f2) f3)
  -- the end map near the point
  have hxd : HasFDerivAt (fun p => P.x (τ p) + h p) (τ'.smulRight (reeb H (P.x (τ (s, t)))) + h') (s, t) :=
    by
    have g1 : HasFDerivAt (fun p => P.x (τ p)) _ (s, t) :=
      HasFDerivAt.comp (g := P.x) (f := τ) (s, t) (P.hasDerivAt (τ (s, t))).hasFDerivAt hτd
    refine (g1.add hhd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun a => ?_
    simp [hh']
  set x₀ := P.x (τ (s, t)) with hx₀
  have hx₀S : x₀ ∈ energySurface H := P.mem _
  obtain ⟨hball, hLip⟩ := hK x₀ hx₀S
  set y := x₀ + h (s, t) with hy
  have hyin : y ∈ closedBall x₀ δ₀ := by rw [mem_closedBall, dist_eq_norm, hy, add_sub_cancel_left]; exact hhδ
  have hy0 : y ≠ 0 := hball hyin
  have hpd := ((contDiffAt_aCoord_proj H hH y hy0).2.differentiableAt (by simp)).hasFDerivAt
  have hwd := hpd.comp (s, t) hxd
  have hev' : endW H u e =ᶠ[𝓝 (s, t)] (proj H ∘ fun p => P.x (τ p) + h p) := by
    have : {p : ℝ × ℝ | s₀ < p.1} ∈ 𝓝 (s, t) := (isOpen_lt continuous_const continuous_fst).mem_nhds (by simp; linarith)
    filter_upwards [this] with p hp
    exact (hform p.1 (le_of_lt hp) p.2).2
  have hval : W H (endW H u e (s, t)) (fderiv ℝ (endW H u e) (s, t) a) = La H y (τ' a • reeb H x₀ + h' a) := by
    rw [hev'.fderiv_eq, hwd.fderiv, hev'.eq_of_nhds]
    rfl
  rw [hval, map_add, map_smul]
  obtain ⟨hLa, hLb⟩ := hLip y hyin
  have g1 : ‖La H y (reeb H x₀)‖ ≤ D * (E * (M + 1)) * Rb := by
    have e1 : La H y (reeb H x₀) = (La H y - La H x₀) (reeb H x₀) := by
      rw [ContinuousLinearMap.sub_apply, La_reeb hH P, sub_zero]
    rw [e1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have e2 := hLb x₀ (mem_closedBall_self hδ₀.le)
    rw [hy, add_sub_cancel_left] at e2
    gcongr
    · exact e2.trans (by gcongr)
    · exact hRb' _
  have g2 : ‖La H y (h' a)‖ ≤ D * (E * Kh * ‖a‖) := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  calc _ ≤ ‖τ' a • La H y (reeb H x₀)‖ + ‖La H y (h' a)‖ := norm_add_le _ _
    _ ≤ (|ε * P.T| + 1) * ‖a‖ * (D * (E * (M + 1)) * Rb) + D * (E * Kh * ‖a‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hτn a
    _ = _ := by ring

end CJE

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (u : ℂ → V 1) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u e P ε μ v) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ (t : ℝ) (a : ℝ × ℝ),
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (endW H u e (s, t)) -
          Jtilde H (fun _ => 0) (endW H u e (s, t))) (fderiv ℝ (endW H u e) (s, t) a)‖ ≤
        C * Real.exp (ε * μ * s) * ‖a‖ :=
  CJE.main H hH J u e P ε μ v hv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal Real

/-- Exponential decay of the contact component of the derivative along an end with an asymptotic eigenvector. Let `u` have an
asymptotic eigenvalue `μ` along the end `e`, with sign `ε`, and let `w(s, t) = proj (u (e s t))`. The projection of `Dw(s, t) a` to
the contact plane at `w(s, t)` along the radial and the Reeb direction is `(J̃_{id} - J̃_0)(w(s, t)) (Dw(s, t) a)` (`id` and `0` the
constant fields); for large `s` it is at most `C e^{εμs} ‖a‖`, uniformly in `t`. -/
theorem xiPart_fderiv_endW_le_of_hasAsymptoticEigenvector (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (u : ℂ → V 1) (e : ℝ → ℝ → ℂ) (P : ReebOrbit H) (ε μ : ℝ) (v : ℝ → V 1)
    (hv : HasAsymptoticEigenvector H J u e P ε μ v) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ∀ (t : ℝ) (a : ℝ × ℝ),
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (endW H u e (s, t)) -
          Jtilde H (fun _ => 0) (endW H u e (s, t))) (fderiv ℝ (endW H u e) (s, t) a)‖ ≤
        C * Real.exp (ε * μ * s) * ‖a‖ := by
  first
  | exact _root_.solution H hH J u e P ε μ v hv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
