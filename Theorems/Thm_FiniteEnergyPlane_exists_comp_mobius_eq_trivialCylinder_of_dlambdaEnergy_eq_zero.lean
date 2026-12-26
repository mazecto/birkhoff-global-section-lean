import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_zero_of_forall_ne_ray
import Theorems.Thm_FiniteEnergyPlane_mobius_disk_automorphism
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.Thm_FiniteEnergyPlane_continuousAt_reeb
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_piDs_ne_zero_iff_dlambdaDensity_pos
import Theorems.Thm_FiniteEnergyPlane_crEquations_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Theorems.Thm_FiniteEnergyPlane_isInXi_piXi_and_omega0_piXi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_isDiskCurve
import Theorems.Thm_FiniteEnergyPlane_tendsto_aCoord_atBot_of_isNondegenerateEnd
import Theorems.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_comp_add
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.OpenPos

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem zcy_ccw_eq (ρ t : ℝ) : ccwLoop ρ t = ρ * ccwLoop 1 t := by simp [ccwLoop]

private theorem zcy_ccw_norm (ρ t : ℝ) (h : 0 ≤ ρ) : ‖ccwLoop ρ t‖ = ρ := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h]

private theorem zcy_ccw_periodic (ρ : ℝ) : Function.Periodic (ccwLoop ρ) 1 := by
  intro t
  unfold ccwLoop
  have : (((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I) =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem zcy_ccw_cont (ρ : ℝ) : Continuous (ccwLoop ρ) := by
  unfold ccwLoop; fun_prop

/-- Local index of a zero of a holomorphic function. -/
private theorem zcy_local_index (F : ℂ → ℂ) (p : ℂ) (hF : AnalyticAt ℂ F p) (hp : F p = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 p, F z = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ (m = 1 → deriv F p ≠ 0) ∧ ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => F (p + ccwLoop ρ t)) (m : ℤ) := by
  obtain ⟨m, g, hg, hg0, hFg⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have := hFg.self_of_nhds
      simp [hp] at this
      exact absurd this.symm hg0
    · exact h
  refine ⟨m, hm, fun h1 => ?_, ?_⟩
  · subst h1
    have h2 : HasDerivAt (fun z => (z - p) ^ 1 • g z) (g p) p := by
      have := ((hasDerivAt_id p).sub_const p).mul hg.differentiableAt.hasDerivAt
      exact (this.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp)).congr_deriv
        (by simp)
    rw [(h2.congr_of_eventuallyEq hFg).deriv]
    exact hg0
  have h1 : ∀ᶠ z in 𝓝 p, F z = (z - p) ^ m • g z ∧ ContinuousAt g z ∧ ‖g z - g p‖ < ‖g p‖ := by
    refine hFg.and ((hg.eventually_analyticAt.mono fun z hz => hz.continuousAt).and ?_)
    have := (hg.continuousAt.sub_const (g p)).norm
    exact this.eventually_lt_const (by simpa using hg0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r, hr, fun ρ hρ => ?_⟩
  have hmem : ∀ t, p + ccwLoop ρ t ∈ ball p r := fun t => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, zcy_ccw_norm _ _ hρ.1.le]; exact hρ.2
  have hρm : (0 : ℝ) < ρ ^ m := pow_pos hρ.1 m
  have hw0 : HasLoopWind (fun t => ((ρ ^ m : ℝ) : ℂ) * g (p + ccwLoop ρ t)) 0 := by
    refine hasLoopWind_zero_of_forall_ne_ray _ ?_ ?_ (-g p) (neg_ne_zero.2 hg0) ?_
    · refine continuous_const.mul (continuous_iff_continuousAt.2 fun t => ?_)
      exact ContinuousAt.comp (g := g) (hball _ (hmem t)).2.1
        (continuous_const.add (zcy_ccw_cont ρ)).continuousAt
    · intro t
      simp only [zcy_ccw_periodic ρ t]
    · intro t s hs h
      have h3 := (hball _ (hmem t)).2.2
      set G := g (p + ccwLoop ρ t)
      have h4 : G = -((s / ρ ^ m : ℝ) : ℂ) * g p := by
        have : ((ρ ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρm.ne'
        apply mul_left_cancel₀ this
        rw [h]
        push_cast
        have h5 : (ρ : ℂ) ^ m ≠ 0 := by exact_mod_cast hρm.ne'
        field_simp
      have h6 : G - g p = -(((s / ρ ^ m + 1 : ℝ)) : ℂ) * g p := by rw [h4]; push_cast; ring
      have h7 : 0 ≤ s / ρ ^ m := div_nonneg hs hρm.le
      rw [h6, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
      nlinarith [norm_nonneg (g p)]
  have h8 := hasLoopWind_mul (hasLoopWind_ccwLoop_pow m) hw0
  rw [add_zero] at h8
  convert h8 using 2 with t
  rw [(hball _ (hmem t)).1, add_sub_cancel_left, zcy_ccw_eq, mul_pow, smul_eq_mul]
  push_cast
  ring

private theorem zcy_blaschke (F : ℂ → ℂ) (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (hFc : ContinuousOn F (closedBall 0 1)) (hFd : DifferentiableOn ℂ F (ball 0 1 \ Γ))
    (hF1 : ∀ z ∈ sphere (0 : ℂ) 1, ‖F z‖ = 1)
    (hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, F z = 0 ↔ z ∈ Γ)
    (hN : ∃ k N : ℤ, k * N = 1 ∧ HasLoopWind (fun t => F (ccwLoop 1 t)) N) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧ (Γ : Set ℂ) = {-(Complex.exp (α * Complex.I) * a)} ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        F (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) = z := by
  classical
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hpun : ∀ p ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] p, z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro p hp
    have h1 : ((Γ.erase p : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 p :=
      (Γ.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp),
      self_mem_nhdsWithin] with z hz1 hz2 hz3
    refine ⟨hz2, fun h => hz1 ?_⟩
    simp only [Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
    exact ⟨h, hz3⟩
  have hUo : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
    isOpen_ball.sdiff Γ.finite_toSet.isClosed
  have han : ∀ p ∈ ball (0 : ℂ) 1, AnalyticAt ℂ F p := fun p hp =>
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ((hpun p hp).mono fun z hz => (hFd z hz).differentiableAt (hUo.mem_nhds hz))
      ((hFc p (hsub hp)).continuousAt (closedBall_mem_nhds_of_mem hp))
  have hd : DifferentiableOn ℂ F (ball 0 1) := fun p hp =>
    (han p hp).differentiableAt.differentiableWithinAt
  have hidx : ∀ p ∈ Γ, ∃ m : ℕ, 1 ≤ m ∧ (m = 1 → deriv F p ≠ 0) ∧ ∃ r > (0 : ℝ),
      ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t => F (p + ccwLoop ρ t)) (m : ℤ) := by
    intro p hp
    have hpb := hΓ (Finset.mem_coe.2 hp)
    refine zcy_local_index F p (han p hpb) ((hF0 p (hsub hpb)).2 hp) fun h => ?_
    obtain ⟨z, hz1, hz2⟩ := ((hpun p hpb).and (nhdsWithin_le_nhds h)).exists
    exact hz1.2 (Finset.mem_coe.2 ((hF0 z (hsub hz1.1)).1 hz2))
  choose! m hm1 hmd hmw using hidx
  obtain ⟨k, N, hkN, hw⟩ := hN
  have hsum := hasLoopWind_ccwLoop_eq_sum F Γ 0 1 one_pos (fun p hp => hΓ hp)
    (hFc.mono Set.diff_subset) (fun z hz h => hz.2 ((hF0 z hz.1).1 h)) (fun p => (m p : ℤ)) hmw
  simp only [zero_add] at hsum
  have hNs := hasLoopWind_unique hw hsum
  have hN0 : 0 ≤ N := by rw [hNs]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hN1 : N = 1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k (by rw [mul_comm]; exact hkN)) with h | h
    · exact h
    · omega
  have hs1 : ∑ p ∈ Γ, m p = 1 := by
    have : ((∑ p ∈ Γ, m p : ℕ) : ℤ) = 1 := by push_cast; rw [← hNs, hN1]
    exact_mod_cast this
  have hcard : Γ.card ≤ 1 := by
    rw [← hs1, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hm1
  have hne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hs1
  obtain ⟨p, hΓp⟩ := Finset.card_eq_one.1 (le_antisymm hcard hne.card_pos)
  subst hΓp
  rw [Finset.sum_singleton] at hs1
  have hder : deriv F p ≠ 0 := hmd p (Finset.mem_singleton_self p) hs1
  have hpb : p ∈ ball (0 : ℂ) 1 := hΓ (by simp)
  have hpn : ‖p‖ < 1 := by simpa using hpb
  have hden : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) p * z ≠ 0 := by
    intro z hz h
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have h1 : ‖(starRingEnd ℂ) p * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg p, norm_nonneg z]
  set G : ℂ → ℂ := fun z => dslope F p z * (1 - (starRingEnd ℂ) p * z) with hG
  have hslope : ∀ z, F z = (z - p) * dslope F p z := by
    intro z
    have := sub_smul_dslope F p z
    rw [(hF0 p (hsub hpb)).2 (Finset.mem_singleton_self p), sub_zero, smul_eq_mul] at this
    exact this.symm
  have hGc : ContinuousOn G (closedBall 0 1) :=
    ((continuousOn_dslope (closedBall_mem_nhds_of_mem hpb)).2
      ⟨hFc, (han p hpb).differentiableAt⟩).mul (by fun_prop)
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hpb)).2 hd).mul (by fun_prop)
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, G z ≠ 0 := by
    intro z hz
    refine mul_ne_zero ?_ (hden z hz)
    by_cases hzp : z = p
    · rw [hzp, dslope_same]; exact hder
    · intro h
      have h1 : F z = 0 := by rw [hslope z, h, mul_zero]
      exact hzp (Finset.mem_singleton.1 ((hF0 z hz).1 h1))
  have hG1 : ∀ z ∈ sphere (0 : ℂ) 1, ‖G z‖ = 1 := by
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa using hz
    have h1 : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]; simp
    have h2 : ‖1 - (starRingEnd ℂ) p * z‖ = ‖z - p‖ := by
      have : 1 - (starRingEnd ℂ) p * z = z * (starRingEnd ℂ) (z - p) := by
        rw [map_sub]; linear_combination -h1
      rw [this, norm_mul, RCLike.norm_conj, hzn, one_mul]
    rw [hG]
    simp only [norm_mul, h2]
    rw [mul_comm, ← norm_mul, ← hslope, hF1 z hz]
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball _ one_ne_zero
  have hdc : DiffContOnCl ℂ G (ball 0 1) := ⟨hGd, by rw [hcl]; exact hGc⟩
  have hdi : DiffContOnCl ℂ (fun z => (G z)⁻¹) (ball 0 1) :=
    ⟨hGd.inv fun z hz => hG0 z (hsub hz), by rw [hcl]; exact hGc.inv₀ hG0⟩
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖G z‖ ≤ 1 := fun z hz =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
      (fun w hw => (hG1 w (hfr ▸ hw)).le) (hcl ▸ hz)
  have hge : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ ‖G z‖ := fun z hz => by
    have := Complex.norm_le_of_forall_mem_frontier_norm_le (C := 1) isBounded_ball hdi
      (fun w hw => by rw [norm_inv, hG1 w (hfr ▸ hw), inv_one]) (hcl.symm ▸ hz)
    rw [norm_inv] at this
    exact (inv_le_one₀ (norm_pos_iff.2 (hG0 z hz))).1 this
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set u : ℂ := G 0 with hu
  have hun : ‖u‖ = 1 := le_antisymm (hle 0 (hsub h0b)) (hge 0 (hsub h0b))
  have hconst : ∀ z ∈ closedBall (0 : ℂ) 1, G z = u := by
    have h1 : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun z hz => by
      change ‖G z‖ ≤ ‖u‖
      rw [hun]; exact hle z (hsub hz)
    have h2 := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hdc h0b h1
    intro z hz
    exact h2 (hcl.symm ▸ hz)
  have hkey : ∀ z ∈ closedBall (0 : ℂ) 1, F z * (1 - (starRingEnd ℂ) p * z) = u * (z - p) := by
    intro z hz
    rw [← hconst z hz, hslope z, hG]; ring
  have huu : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hun]; simp
  set α : ℝ := Complex.arg ((starRingEnd ℂ) u) with hα
  have hexp : Complex.exp (α * Complex.I) = (starRingEnd ℂ) u := by
    have := Complex.norm_mul_exp_arg_mul_I ((starRingEnd ℂ) u)
    rw [RCLike.norm_conj, hun] at this
    simpa using this
  have han' : ‖-(u * p)‖ < 1 := by rw [norm_neg, norm_mul, hun, one_mul]; exact hpn
  refine ⟨-(u * p), α, han', ?_, fun z hz => ?_⟩
  · rw [hexp, Finset.coe_singleton]
    congr 1
    linear_combination -p * huu
  · obtain ⟨hD, -, himg, -, -⟩ := mobius_disk_automorphism (-(u * p)) han' α _ fun _ => rfl
    have hφ : Complex.exp (α * Complex.I) *
        ((z - -(u * p)) / (1 - (starRingEnd ℂ) (-(u * p)) * z)) ∈ closedBall (0 : ℂ) 1 :=
      himg ▸ Set.mem_image_of_mem _ hz
    have hDz := (hD z hz).1
    have h1 := hkey _ hφ
    set y := Complex.exp (α * Complex.I) *
        ((z - -(u * p)) / (1 - (starRingEnd ℂ) (-(u * p)) * z)) with hy
    have hyD : y * (1 - (starRingEnd ℂ) (-(u * p)) * z) = (starRingEnd ℂ) u * (z + u * p) := by
      rw [hy, hexp, mul_assoc, div_mul_cancel₀ _ hDz]; ring
    have hy0 := hden y hφ
    rw [map_neg, map_mul] at hyD hDz
    set D := 1 - -((starRingEnd ℂ) u * (starRingEnd ℂ) p) * z with hDdef
    apply mul_right_cancel₀ (mul_ne_zero hy0 hDz)
    have h2 : (1 - (starRingEnd ℂ) p * y) * D = 1 - (starRingEnd ℂ) p * p := by
      rw [hDdef] at hyD ⊢
      linear_combination (-(starRingEnd ℂ) p) * hyD - (starRingEnd ℂ) p * p * huu
    have h3 : (y - p) * D = (starRingEnd ℂ) u * z * (1 - (starRingEnd ℂ) p * p) := by
      rw [hDdef] at hyD ⊢
      linear_combination hyD + p * huu
    calc F y * ((1 - (starRingEnd ℂ) p * y) * D) = u * ((y - p) * D) := by
          linear_combination D * h1
      _ = z * ((1 - (starRingEnd ℂ) p * y) * D) := by
          rw [h3, h2]; linear_combination z * (1 - (starRingEnd ℂ) p * p) * huu

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A curve in `S` with velocity `μ R` is a time change of the Reeb flow. -/
private theorem zcy_timeChange {n : ℕ} (H : V n → ℝ) (Φ : ℝ → V n → V n)
    (hΦc : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
      fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x))
    (q : ℝ → V n) (μ τ : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hqS : ∀ s ∈ Set.Icc 0 b, q s ∈ energySurface H)
    (hτ0 : τ 0 = 0) (hτ : ∀ s ∈ Set.Icc 0 b, HasDerivWithinAt τ (μ s) (Set.Icc 0 b) s)
    (hq : ∀ s ∈ Set.Icc 0 b, HasDerivWithinAt q (μ s • reeb H (q s)) (Set.Icc 0 b) s) :
    ∀ s ∈ Set.Icc 0 b, q s = Φ (τ s) (q 0) := by
  have key : ∀ s ∈ Set.Icc 0 b,
      HasDerivWithinAt (fun s => Φ (-τ s) (q s)) 0 (Set.Icc 0 b) s := by
    intro s hs
    have hd := (hΦc.differentiable (by simp) (-τ s, q s)).hasFDerivAt
    set L := fderiv ℝ (fun p : ℝ × V n => Φ p.1 p.2) (-τ s, q s) with hL
    have h1 : L (1, 0) = reeb H (Φ (-τ s) (q s)) := by
      have hc : HasDerivAt (fun r : ℝ => (r, q s)) ((1 : ℝ), (0 : V n)) (-τ s) :=
        HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ _)
      exact (hd.comp_hasDerivAt (-τ s) hc).unique (hΦR (-τ s) (q s) (hqS s hs)).1
    have h2 : ∀ v, L (0, v) = fderiv ℝ (Φ (-τ s)) (q s) v := by
      intro v
      have hc : HasFDerivAt (fun x : V n => (-τ s, x)) (ContinuousLinearMap.inr ℝ ℝ (V n)) (q s) :=
        hasFDerivAt_prodMk_right _ _
      have := (hd.comp (q s) hc).fderiv
      have h3 : fderiv ℝ (Φ (-τ s)) (q s) = L.comp (ContinuousLinearMap.inr ℝ ℝ (V n)) := this
      rw [h3]; simp
    have hc : HasDerivWithinAt (fun s => (-τ s, q s)) (-μ s, μ s • reeb H (q s)) (Set.Icc 0 b) s :=
      (hτ s hs).neg.prodMk (hq s hs)
    have h4 := hd.comp_hasDerivWithinAt s hc
    have h5 : L (-μ s, μ s • reeb H (q s)) = 0 := by
      have : ((-μ s, μ s • reeb H (q s)) : ℝ × V n) =
          (-μ s) • ((1 : ℝ), (0 : V n)) + μ s • ((0 : ℝ), reeb H (q s)) := by simp
      rw [this, map_add, map_smul, map_smul, h1, h2, (hΦR _ _ (hqS s hs)).2]
      simp
    rw [h5] at h4
    exact h4
  intro s hs
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
  have hc := (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x hx => key x hx) (fun x _ => by simp) h0 hs
  have h6 : Φ (-τ s) (q s) = q 0 := by
    have : Φ (-τ s) (q s) - Φ (-τ 0) (q 0) = 0 := by
      rw [← norm_le_zero_iff]; simpa using hc
    rw [sub_eq_zero.1 this, hτ0, neg_zero, hΦ0]
  rw [← h6, hΦa, add_neg_cancel, hΦ0]

/-- With zero `dλ`-density the derivative of `proj ∘ u` is a multiple of the Reeb field. -/
private theorem zcy_fderiv_proj (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V 1) (hu0 : ∀ z ∈ U, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) U u) {z : ℂ} (hz : z ∈ U)
    (hzero : ¬ 0 < dlambdaDensity H u z) (h : ℂ) :
    fderiv ℝ (fun y => proj H (u y)) z h =
      liouville (proj H (u z)) (fderiv ℝ (fun y => proj H (u y)) z h) •
        reeb H (proj H (u z)) := by
  have hS := proj_mem_energySurface H hH _ (hu0 z hz)
  obtain ⟨-, -, hcr⟩ := crEquations_aCoord_proj H hH J hJ u z (hhol z hz).1 (hu0 z hz) (hhol z hz).2
  obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hdw : DifferentiableAt ℝ (fun y => proj H (u y)) z :=
    ((hprojs.contDiffAt (isOpen_ne.mem_nhds (hu0 z hz))).differentiableAt (by simp)).comp z
      (hhol z hz).1
  set w := fun y => proj H (u y) with hw
  have hdH : ∀ h, fderiv ℝ H (w z) (fderiv ℝ w z h) = 0 := by
    have h1 : HasFDerivAt (fun y => H (w y)) ((fderiv ℝ H (w z)).comp (fderiv ℝ w z)) z :=
      ((hH.1.differentiable (by simp)) _).hasFDerivAt.comp z hdw.hasFDerivAt
    have h2 : (fun y => H (w y)) =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact proj_mem_energySurface H hH _ (hu0 y hy)
    have h3 := h1.unique ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq h2)
    intro h
    exact DFunLike.congr_fun h3 h
  have hpi : piDs H u z = 0 := by
    by_contra hne
    exact hzero ((piDs_ne_zero_iff_dlambdaDensity_pos H hH J hJ U hU u hu0 hhol hz).1 hne)
  have hxi := fun h => (isInXi_piXi_and_omega0_piXi H hH (w z) hS _ _ (hdH h) (hdH h)).1
  have hs0 : piXi H (w z) (ds w z) = 0 := by
    have := eq_xiCoordC_smul_xiFrame H hH hS (hxi 1)
    have h4 : xiCoordC H (w z) (piXi H (w z) (fderiv ℝ w z 1)) = 0 := hpi
    rw [h4] at this
    exact this.trans (by simp)
  have ht0 : piXi H (w z) (dt w z) = 0 := by
    have h5 := (hJ.2 (w z) hS _ _ (hxi Complex.I) (hxi Complex.I)).2.1
    have h6 : J (w z) (piXi H (w z) (dt w z)) = 0 := by
      have := hcr
      rw [hs0, zero_add] at this
      exact this
    have h7 : J (w z) (J (w z) (piXi H (w z) (dt w z))) = -piXi H (w z) (dt w z) := h5
    rw [h6, map_zero] at h7
    exact neg_eq_zero.1 h7.symm
  have e1 : ds w z = liouville (w z) (ds w z) • reeb H (w z) := sub_eq_zero.1 hs0
  have e2 : dt w z = liouville (w z) (dt w z) • reeb H (w z) := sub_eq_zero.1 ht0
  have hlin : ∀ c : ℝ, liouville (w z) (c • reeb H (w z)) = c := by
    intro c
    have hr := (reeb_spec H hH _ hS).2.1
    have : liouville (w z) (c • reeb H (w z)) = c * liouville (w z) (reeb H (w z)) := by
      simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i, j0 (w z) i * (c * reeb H (w z) i) = c * ∑ i, j0 (w z) i * reeb H (w z) i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      ring
    rw [this, hr, mul_one]
  have e3 : fderiv ℝ w z h = (h.re * liouville (w z) (ds w z) + h.im * liouville (w z) (dt w z)) •
      reeb H (w z) := by
    have : h = h.re • (1 : ℂ) + h.im • Complex.I := by
      simp [Complex.re_add_im]
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    change h.re • ds w z + h.im • dt w z = _
    rw [add_smul, mul_smul, mul_smul, ← e1, ← e2]
  rw [e3, hlin]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem zcy_continuous_j0 {n : ℕ} : Continuous (j0 : V n → V n) := by
  refine continuous_pi fun k => ?_
  unfold j0
  split_ifs
  · exact (continuous_apply _).neg
  · exact continuous_apply _

private theorem zcy_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  simp only [liouvilleCLM, liouville, omega0, dot, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem zcy_continuous_liouvilleCLM {n : ℕ} :
    Continuous (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  have h : ∀ k : Fin (2 * (n + 1)), Continuous fun x : V n => j0 x k := fun k =>
    (continuous_apply k).comp zcy_continuous_j0
  unfold liouvilleCLM
  fun_prop

/-- Local lift: near `z₁ ∈ T` a map whose derivative is a multiple of the Reeb field moves along one
trajectory, with a time that is differentiable at `z₁`. -/
private theorem zcy_lift {n : ℕ} (H : V n → ℝ) (Φ : ℝ → V n → V n)
    (hΦc : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
      fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x))
    (T : Set ℂ) (w : ℂ → V n) (D : ℂ → ℂ →L[ℝ] V n)
    (hw : ∀ z ∈ T, HasFDerivWithinAt w (D z) T z) (hD : ContinuousOn D T)
    (hwS : ∀ z ∈ T, w z ∈ energySurface H)
    (hR : ∀ z ∈ T, ∀ h, D z h = liouvilleCLM (w z) (D z h) • reeb H (w z))
    (z₁ : ℂ) (hz₁ : z₁ ∈ T) (hT : ∃ r > 0, Convex ℝ (T ∩ ball z₁ r)) :
    ∃ g : ℂ → ℝ, g z₁ = 0 ∧ HasFDerivWithinAt g ((liouvilleCLM (w z₁)).comp (D z₁)) T z₁ ∧
      ∀ᶠ z in 𝓝[T] z₁, w z = Φ (g z) (w z₁) := by
  obtain ⟨r, hr, hconv⟩ := hT
  set L : ℂ → ℂ →L[ℝ] ℝ := fun z => (liouvilleCLM (w z)).comp (D z) with hL
  have hwc : ContinuousOn w T := fun z hz => (hw z hz).continuousWithinAt
  have hLc : ContinuousOn L T :=
    (zcy_continuous_liouvilleCLM.comp_continuousOn hwc).clm_comp hD
  set cl : ℝ → ℝ := fun s => max 0 (min 1 s) with hcl
  have hclc : Continuous cl := by fun_prop
  have hclI : ∀ s, cl s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcle : ∀ s ∈ Set.Icc (0 : ℝ) 1, cl s = s := fun s hs => by
    simp only [hcl]; rw [min_eq_right hs.2, max_eq_right hs.1]
  set γ : ℂ → ℝ → ℂ := fun z s => z₁ + (cl s) • (z - z₁) with hγ
  have hγc : ∀ z, Continuous (γ z) := fun z => by
    exact continuous_const.add (hclc.smul continuous_const)
  have hγT : ∀ z ∈ T ∩ ball z₁ r, ∀ s, γ z s ∈ T ∩ ball z₁ r := fun z hz s =>
    hconv.add_smul_sub_mem ⟨hz₁, mem_ball_self hr⟩ hz (hclI s)
  have hγn : ∀ z s, ‖γ z s - z₁‖ ≤ ‖z - z₁‖ := fun z s => by
    simp only [hγ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hclI s).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hclI s).2
  have hμc : ∀ z ∈ T ∩ ball z₁ r, Continuous fun s => L (γ z s) (z - z₁) := fun z hz =>
    (hLc.comp_continuous (hγc z) fun s => (hγT z hz s).1).clm_apply continuous_const
  set g : ℂ → ℝ := fun z => ∫ s in (0 : ℝ)..1, L (γ z s) (z - z₁) with hg
  have hg1 : g z₁ = 0 := by simp [hg]
  have hnear : ∀ᶠ z in 𝓝[T] z₁, z ∈ T ∩ ball z₁ r :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ hr))
  refine ⟨g, hg1, ?_, ?_⟩
  · refine HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
    obtain ⟨δ, hδ, hδL⟩ := Metric.continuousWithinAt_iff.1 (hLc z₁ hz₁) c hc
    filter_upwards [hnear, nhdsWithin_le_nhds (ball_mem_nhds z₁ hδ)] with z hz hzδ
    have e1 : g z - g z₁ - L z₁ (z - z₁) =
        ∫ s in (0 : ℝ)..1, (L (γ z s) - L z₁) (z - z₁) := by
      simp only [ContinuousLinearMap.sub_apply]
      rw [intervalIntegral.integral_sub ((hμc z hz).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), hg1]
      simp [hg]
    have e2 : ‖∫ s in (0 : ℝ)..1, (L (γ z s) - L z₁) (z - z₁)‖ ≤ c * ‖z - z₁‖ * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := hδL (hγT z hz s).1 (by
        rw [dist_eq_norm]
        exact (hγn z s).trans_lt (by simpa [dist_eq_norm] using hzδ))
      rw [dist_eq_norm] at this
      exact this.le
    have e3 : g z - g z₁ - ((liouvilleCLM (w z₁)).comp (D z₁)) (z - z₁) =
        g z - g z₁ - L z₁ (z - z₁) := rfl
    rw [e3, e1]
    simpa using e2
  · filter_upwards [hnear] with z hz
    set μ : ℝ → ℝ := fun s => L (γ z s) (z - z₁) with hμ
    have hq : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => w (γ z s))
        (μ s • reeb H (w (γ z s))) (Set.Icc 0 1) s := by
      intro s hs
      have h1 : HasDerivWithinAt (γ z) (z - z₁) (Set.Icc 0 1) s := by
        have h2 : HasDerivWithinAt (fun s : ℝ => z₁ + s • (z - z₁)) (z - z₁) (Set.Icc 0 1) s := by
          have := (((hasDerivAt_id' s).smul_const (z - z₁)).const_add z₁).hasDerivWithinAt
            (s := Set.Icc 0 1)
          rwa [one_smul] at this
        exact h2.congr (fun x hx => by simp only [hγ, hcle x hx]) (by simp only [hγ, hcle s hs])
      have h3 := (hw _ (hγT z hz s).1).comp_hasDerivWithinAt s h1 fun x _ => (hγT z hz x).1
      rw [hR _ (hγT z hz s).1] at h3
      exact h3
    have := zcy_timeChange H Φ hΦc hΦ0 hΦa hΦR (fun s => w (γ z s)) μ
      (fun s => ∫ x in (0 : ℝ)..s, μ x) 1 zero_le_one (fun s _ => hwS _ (hγT z hz s).1)
      (by simp) (fun s _ => ((hμc z hz).integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt)
      hq 1 ⟨zero_le_one, le_rfl⟩
    have e0 : γ z 0 = z₁ := by simp only [hγ, hcle 0 ⟨le_rfl, zero_le_one⟩]; simp
    have e1 : γ z 1 = z := by simp only [hγ, hcle 1 ⟨zero_le_one, le_rfl⟩]; simp
    simp only [e0, e1] at this
    exact this

/-- The Reeb flow translates periodic orbits. -/
private theorem zcy_flow_orbit {n : ℕ} (H : V n → ℝ) (Φ : ℝ → V n → V n)
    (hΦc : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦa : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
      fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x))
    (P : ReebOrbit H) (t τ : ℝ) : Φ t (P.x τ) = P.x (τ + t) := by
  have hpos : ∀ t ≥ 0, ∀ τ, Φ t (P.x τ) = P.x (τ + t) := by
    intro t ht τ
    have := zcy_timeChange H Φ hΦc hΦ0 hΦa hΦR (fun s => P.x (τ + s)) (fun _ => 1) (fun s => s) t ht
      (fun s _ => P.mem _) rfl (fun s _ => (hasDerivAt_id' s).hasDerivWithinAt)
      (fun s _ => by
        rw [one_smul]
        have h1 := (P.hasDerivAt (τ + s)).scomp s ((hasDerivAt_id' s).const_add τ)
        rw [one_smul] at h1
        exact h1.hasDerivWithinAt)
      t ⟨ht, le_rfl⟩
    simp only [add_zero] at this
    exact this.symm
  rcases le_total 0 t with h | h
  · exact hpos t h τ
  · have := hpos (-t) (by linarith) (τ + t)
    rw [add_neg_cancel_right] at this
    rw [← this, hΦa, add_neg_cancel, hΦ0]

/-- Times at which a prime orbit takes the same value differ by a multiple of the period. -/
private theorem zcy_prime {n : ℕ} (H : V n → ℝ) (Φ : ℝ → V n → V n)
    (hor : ∀ (P : ReebOrbit H) (t τ : ℝ), Φ t (P.x τ) = P.x (τ + t))
    (P : ReebOrbit H) (hP : P.IsPrime) (τ τ' : ℝ) (h : P.x τ = P.x τ') :
    ∃ k : ℤ, τ = τ' + k * P.T := by
  have h1 : P.x (τ - τ') = P.x 0 := by
    have e1 := hor P (-τ') τ
    have e2 := hor P (-τ') τ'
    rw [h, e2] at e1
    rw [add_neg_cancel] at e1
    rw [sub_eq_add_neg]; exact e1.symm
  have hper : Function.Periodic P.x P.T := fun τ => P.periodic τ
  set k := toIcoDiv P.T_pos 0 (τ - τ') with hk
  have h2 : τ - τ' - k • P.T ∈ Set.Ico (0 : ℝ) (0 + P.T) := sub_toIcoDiv_zsmul_mem_Ico P.T_pos 0 _
  have h3 : P.x (τ - τ' - k • P.T) = P.x 0 := by rw [hper.sub_zsmul_eq, h1]
  rw [zero_add] at h2
  rcases h2.1.eq_or_lt with h4 | h4
  · refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at h4
    linarith
  · exact absurd h3 (hP _ h4 h2.2)

private theorem zcy_trivCyl {n : ℕ} {H : V n → ℝ} (P : ReebOrbit H) (a τ : ℝ) :
    trivialCylinder P (Complex.exp (((2 * π / P.T : ℝ) : ℂ) * (a + τ * Complex.I))) =
      Real.exp (2 * a) • P.x τ := by
  have hT := P.T_pos
  have hπ := Real.pi_pos
  have hper : Function.Periodic P.x P.T := fun τ => P.periodic τ
  set z := Complex.exp (((2 * π / P.T : ℝ) : ℂ) * (a + τ * Complex.I)) with hz
  have hn : ‖z‖ = Real.exp (2 * π / P.T * a) := by
    rw [hz, Complex.norm_exp]; simp
  have h1 : ‖z‖ ^ (P.T / π) = Real.exp (2 * a) := by
    rw [hn, ← Real.exp_mul]; congr 1; field_simp
  have h2 : Complex.exp (Complex.arg z * Complex.I) =
      Complex.exp (((2 * π / P.T * τ : ℝ) : ℂ) * Complex.I) := by
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    have h4 : z = (‖z‖ : ℂ) * Complex.exp (((2 * π / P.T * τ : ℝ) : ℂ) * Complex.I) := by
      rw [hn, Complex.ofReal_exp, ← Complex.exp_add, hz]
      congr 1; push_cast; ring
    have h5 : (‖z‖ : ℂ) ≠ 0 := by rw [hn]; exact_mod_cast (Real.exp_pos _).ne'
    exact mul_left_cancel₀ h5 (h3.trans h4)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h6 : Complex.arg z = 2 * π / P.T * τ + k * (2 * π) := by
    have : ((Complex.arg z : ℝ) : ℂ) = ((2 * π / P.T * τ + k * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]; push_cast; ring
    exact_mod_cast this
  unfold trivialCylinder
  rw [h1, h6]
  congr 1
  have : P.T * (2 * π / P.T * τ + k * (2 * π)) / (2 * π) = τ + k * P.T := by field_simp
  rw [this]
  exact hper.int_mul k τ

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem zcy_isPreconnected_ball_diff {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected (ball (0 : ℂ) 1 \ s) := by
  set g : ℂ → ℂ := fun z => ((Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) z : ℂ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hgi : Function.Injective g := Subtype.val_injective.comp Homeomorph.unitBall.injective
  have hpre : (g ⁻¹' s).Countable := hs.preimage hgi
  have hconn := hpre.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have himg : g '' (g ⁻¹' s)ᶜ = ball (0 : ℂ) 1 \ s := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Homeomorph.unitBall x).2, hx⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨Homeomorph.unitBall.symm ⟨z, hz⟩, ?_, ?_⟩
      · show g _ ∉ s
        simpa [hg] using hzs
      · simp [hg]
  rw [← himg]
  exact hconn.isPreconnected.image _ hgc.continuousOn

private theorem zcy_density_zero {n : ℕ} (H : V n → ℝ) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ (fun z => proj H (u z)) U) (hzero : dlambdaEnergy H U u = 0) :
    ∀ z ∈ U, ¬ 0 < dlambdaDensity H u z := by
  have hd : ContinuousOn (fderiv ℝ (fun z => proj H (u z))) U :=
    hw.continuousOn_fderiv_of_isOpen hU (by simp)
  have hdc : ContinuousOn (fun z => dlambdaDensity H u z) U := by
    unfold dlambdaDensity omega0 dot ds dt
    refine continuousOn_finset_sum _ fun k _ => ContinuousOn.mul ?_ ?_
    · exact ((continuous_apply k).comp zcy_continuous_j0).comp_continuousOn
        (hd.clm_apply continuousOn_const)
    · exact (continuous_apply k).comp_continuousOn (hd.clm_apply continuousOn_const)
  have hofc : ContinuousOn (fun z => ENNReal.ofReal (dlambdaDensity H u z)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn hdc
  have hae : (fun z => ENNReal.ofReal (dlambdaDensity H u z)) =ᵐ[volume.restrict U]
      fun _ => 0 :=
    (lintegral_eq_zero_iff' (hofc.aemeasurable hU.measurableSet)).1 hzero
  have hd0 := Measure.eqOn_open_of_ae_eq hae hU hofc continuousOn_const
  intro z hz hpos
  have := hd0 hz
  simp only [ENNReal.ofReal_eq_zero] at this
  linarith

/-- A lift of a loop of winding number `k` is quasi-periodic. -/
private theorem zcy_lift_add_int {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hfθ : ∀ t, f t = (‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I))
    (t : ℝ) (m : ℤ) : θ (t + m) = θ t + 2 * π * k * m := by
  have h1 : ∀ t, θ (t + 1) = θ t + 2 * π * k := by
    intro t
    have hs := hasLoopWind_comp_add hf t
    have hn : (‖f t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hf.2.2.1 t)
    have h2 : Complex.exp ((θ (t + 1) : ℂ) * Complex.I) = Complex.exp ((θ t : ℂ) * Complex.I) := by
      have h3 := hfθ (t + 1)
      rw [hf.2.1 t, hfθ t] at h3
      have h4 : ‖(‖f t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)‖ = ‖f t‖ := by rw [← hfθ t]
      rw [h4] at h3
      exact (mul_left_cancel₀ hn h3).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h5 : θ (t + 1) = θ t + 2 * π * j := by
      have : ((θ (t + 1) : ℝ) : ℂ) = ((θ t + 2 * π * j : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hj]; push_cast; ring
      exact_mod_cast this
    have h6 : HasLoopWind (fun s => f (s + t)) j :=
      ⟨hs.1, hs.2.1, hs.2.2.1, fun s => θ (s + t), hθ.comp (continuous_id.add continuous_const),
        fun s => hfθ _, by
          simp only [zero_add]
          rw [add_comm 1 t, h5]; ring⟩
    rw [h5, hasLoopWind_unique h6 hs]
  have hper : Function.Periodic (fun t => θ t - 2 * π * k * t) 1 := by
    intro t; simp only [h1]; ring
  have := hper.int_mul m t
  simp only [mul_one] at this
  linarith

/-- Winding numbers multiply under composition of loops through the circle. -/
private theorem zcy_wind_mul {g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k) {F : ℝ → ℂ} {N : ℤ}
    (hF : HasLoopWind F N) (hF1 : ∀ t, ‖F t‖ = 1) (c : ℝ → ℂ)
    (hc : ∀ t s : ℝ, F t = Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) → c t = g s)
    (hw : HasLoopWind c 1) : k * N = 1 := by
  obtain ⟨-, -, -, θ, hθ, hgθ, hθk⟩ := id hg
  obtain ⟨-, -, -, Θ, hΘ, hFΘ, hΘN⟩ := id hF
  have hψ : ∀ t, c t = g (Θ t / (2 * π)) := fun t => hc t _ (by
    rw [hFΘ t, hF1 t, mul_div_cancel₀ _ (by positivity)]; simp)
  have h1 : HasLoopWind c (k * N) := by
    refine ⟨hw.1, hw.2.1, hw.2.2.1, fun t => θ (Θ t / (2 * π)), hθ.comp (hΘ.div_const _),
      fun t => ?_, ?_⟩
    · rw [hψ t]; exact hgθ _
    · have h2 : Θ 1 / (2 * π) = Θ 0 / (2 * π) + N := by
        rw [eq_add_of_sub_eq hΘN]; field_simp; ring
      simp only
      rw [h2, zcy_lift_add_int hg hθ hgθ]
      push_cast; ring
  exact hasLoopWind_unique h1 hw

private theorem exists_comp_mobius_eq_trivialCylinder_of_dlambdaEnergy_eq_zero_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧ (Γ : Set ℂ) = {-(Complex.exp (α * Complex.I) * a)} ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 →
        v (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) =
          trivialCylinder P z := by
  classical
  obtain ⟨⟨ρ, hemb, hell⟩, hesph, -, -, -, huniq⟩ := he
  have hv' := hv
  obtain ⟨hΓ, hvs, hv0, hhol, -, c, hcb, hcw⟩ := hv
  obtain ⟨hes, hρ, heS, hei, hed⟩ := hemb
  have hKρ : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have hbot : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot := fun z hz => by
    obtain ⟨Q, hQ⟩ := hends z hz
    exact tendsto_aCoord_atBot_of_isNondegenerateEnd H Q v z hQ
  obtain ⟨-, hpos, -⟩ := aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ
    ⟨hes, hρ, heS, hei, hed⟩ z₀ (closedBall 0 1) hKρ Γ v hv' hbot
  obtain ⟨Φ, hΦc, hΦ0, hΦa, -, hΦH, hΦR'⟩ := exists_reebFlow H hH
  have hΦR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t ∧
      fderiv ℝ (Φ t) x (reeb H x) = reeb H (Φ t x) := fun t x hx =>
    ⟨(hΦR' t x hx).1, (hΦR' t x hx).2.1⟩
  have hor := zcy_flow_orbit H Φ hΦc hΦ0 hΦa hΦR
  obtain ⟨-, hprojs, hacs, hdec, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set T : Set ℂ := closedBall 0 1 \ (Γ : Set ℂ) with hTdef
  set U : Set ℂ := ball 0 1 \ (Γ : Set ℂ) with hUdef
  have hΓc : IsOpen ((Γ : Set ℂ)ᶜ) := Γ.finite_toSet.isClosed.isOpen_compl
  have hUo : IsOpen U := isOpen_ball.inter hΓc
  have hUT : U ⊆ T := fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
  have hTU : T ⊆ closure U := by
    intro z hz
    have h1 : z ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hz.1
    have h2 := hΓc.inter_closure ⟨hz.2, h1⟩
    rwa [Set.inter_comm] at h2
  have hTcv : ∀ z ∈ T, ∃ r > 0, Convex ℝ (T ∩ ball z r) := by
    intro z hz
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hΓc z hz.2
    refine ⟨r, hr, ?_⟩
    have : T ∩ ball z r = closedBall 0 1 ∩ ball z r := by
      ext y; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hrs h.2⟩, h.2⟩⟩
    rw [this]
    exact (convex_closedBall _ _).inter (convex_ball _ _)
  have hTud : UniqueDiffOn ℝ T := by
    refine UniqueDiffOn.inter (uniqueDiffOn_convex (convex_closedBall 0 1) ?_) hΓc
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩
  have hTc : IsPreconnected T :=
    (zcy_isPreconnected_ball_diff Γ.finite_toSet.countable).subset_closure hUT hTU
  set w : ℂ → V 1 := fun z => proj H (v z) with hw
  set a : ℂ → ℝ := fun z => aCoord H (v z) with ha
  have hwT : ContDiffOn ℝ ∞ w T := hprojs.comp hvs fun z hz => hv0 z hz
  have haT : ContDiffOn ℝ ∞ a T := hacs.comp hvs fun z hz => hv0 z hz
  have hwS : ∀ z ∈ T, w z ∈ energySurface H := fun z hz =>
    proj_mem_energySurface H hH _ (hv0 z hz)
  have hdens := zcy_density_zero H U hUo v (hwT.mono hUT) hzero
  set D : ℂ → ℂ →L[ℝ] V 1 := fderivWithin ℝ w T with hDdef
  have hDd : ∀ z ∈ T, HasFDerivWithinAt w (D z) T z := fun z hz =>
    (hwT.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hDc : ContinuousOn D T := hwT.continuousOn_fderivWithin hTud (by simp)
  have hDU : ∀ z ∈ U, D z = fderiv ℝ w z := fun z hz =>
    fderivWithin_of_mem_nhds (mem_of_superset (hUo.mem_nhds hz) hUT)
  have hRc : ContinuousOn (fun z => reeb H (w z)) T := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := reeb H) (continuousAt_reeb H hH _ (hwS z hz))
      (hwT.continuousOn z hz)
  have hR : ∀ z ∈ T, ∀ h, D z h = liouvilleCLM (w z) (D z h) • reeb H (w z) := by
    intro z hz h
    have h1 : Set.EqOn (fun z => D z h) (fun z => liouvilleCLM (w z) (D z h) • reeb H (w z)) U := by
      intro y hy
      simp only [zcy_liouvilleCLM_apply]
      rw [hDU y hy]
      exact zcy_fderiv_proj H hH J hJ U hUo v (fun z hz => hv0 z (hUT hz)) hhol hy (hdens y hy) h
    have h2 : ContinuousOn (fun z => D z h) T := hDc.clm_apply continuousOn_const
    exact h1.of_subset_closure h2
      (((zcy_continuous_liouvilleCLM.comp_continuousOn hwT.continuousOn).clm_apply h2).smul hRc)
      hUT hTU hz
  have hlift := fun z₁ hz₁ => zcy_lift H Φ hΦc hΦ0 hΦa hΦR T w D hDd hDc hwS hR z₁ hz₁ (hTcv z₁ hz₁)
  -- the boundary
  have hsphT : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ T := fun z hz =>
    ⟨sphere_subset_closedBall hz, fun h => by
      have h1 := hΓ h
      rw [mem_sphere] at hz; rw [mem_ball] at h1; linarith⟩
  have hccS : ∀ t, ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm]; exact zcy_ccw_norm 1 t zero_le_one
  have hccT : ∀ t, ccwLoop 1 t ∈ T := fun t => hsphT _ (hccS t)
  have hbS : ∀ t, v (ccwLoop 1 t) ∈ energySurface H := fun t => by
    rw [(hcb t).2]; exact heS (hKρ (hcb t).1)
  have hba : ∀ t, a (ccwLoop 1 t) = 0 := fun t =>
    aCoord_eq_zero_of_mem_energySurface H hH _ (hbS t)
  have hvw : ∀ z ∈ T, v z = Real.exp (2 * a z) • w z := fun z hz => (hdec _ (hv0 z hz)).2
  have hbw : ∀ t, w (ccwLoop 1 t) = v (ccwLoop 1 t) := fun t => by
    rw [hvw _ (hccT t), hba t]; simp
  have hccd : ∀ t, HasDerivAt (ccwLoop 1) (2 * π * Complex.I * ccwLoop 1 t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I) (2 * π * Complex.I) t := by
      have h2 := ((hasDerivAt_id' t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
      refine h2.congr_deriv ?_
      push_cast; ring
    have h3 := h1.cexp.const_mul ((1 : ℝ) : ℂ)
    refine h3.congr_deriv ?_
    unfold ccwLoop; ring
  set q : ℝ → V 1 := fun t => w (ccwLoop 1 t) with hq
  set μ : ℝ → ℝ := fun t => liouvilleCLM (w (ccwLoop 1 t))
    (D (ccwLoop 1 t) (2 * π * Complex.I * ccwLoop 1 t)) with hμ
  have hccc : Continuous (ccwLoop 1) := zcy_ccw_cont 1
  have hqd : ∀ t, HasDerivAt q (μ t • reeb H (q t)) t := by
    intro t
    have h1 := (hDd _ (hccT t)).comp_hasDerivWithinAt (s := Set.univ) t
      (hccd t).hasDerivWithinAt fun x _ => hccT x
    rw [hasDerivWithinAt_univ, hR _ (hccT t)] at h1
    exact h1
  have hμc : Continuous μ :=
    (zcy_continuous_liouvilleCLM.comp (hwT.continuousOn.comp_continuous hccc hccT)).clm_apply
      ((hDc.comp_continuous hccc hccT).clm_apply (continuous_const.mul hccc))
  have hμpos : ∀ t, 0 < μ t := by
    intro t
    have h1 := hpos t
    have h2 : (fun s => v (ccwLoop 1 s)) = q := funext fun s => (hbw s).symm
    rw [h2, (hqd t).deriv, ← hbw t, ← zcy_liouvilleCLM_apply, map_smul,
      zcy_liouvilleCLM_apply] at h1
    change 0 < μ t • liouville (q t) (reeb H (q t)) at h1
    rw [(reeb_spec H hH (q t) (hwS _ (hccT t))).2.1, smul_eq_mul, mul_one] at h1
    exact h1
  set S : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..s, μ x with hS
  have hSd : ∀ s, HasDerivAt S (μ s) s := fun s => (hμc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun s => (hSd s).continuousAt
  have hS0 : S 0 = 0 := by simp [hS]
  have hS1 : 0 < S 1 :=
    intervalIntegral.intervalIntegral_pos_of_pos (hμc.intervalIntegrable _ _) hμpos one_pos
  have hqS := zcy_timeChange H Φ hΦc hΦ0 hΦa hΦR q μ S 1 zero_le_one (fun s _ => hwS _ (hccT s))
    hS0 (fun s _ => (hSd s).hasDerivWithinAt) (fun s _ => (hqd s).hasDerivWithinAt)
  have hq0S : q 0 ∈ energySurface H := hwS _ (hccT 0)
  have hq1 : Φ (S 1) (q 0) = q 0 := by
    rw [← hqS 1 ⟨zero_le_one, le_rfl⟩]
    have := zcy_ccw_periodic 1 0
    rw [zero_add] at this
    simp only [hq, this]
  let Q : ReebOrbit H :=
    { x := fun t => Φ t (q 0)
      T := S 1
      T_pos := hS1
      mem := fun τ => by
        change H _ = 1
        rw [hΦH]; exact hq0S
      hasDerivAt := fun τ => (hΦR τ _ hq0S).1
      periodic := fun τ => by
        change Φ (τ + S 1) (q 0) = Φ τ (q 0)
        rw [← hΦa, hq1] }
  have hQr : Set.range Q.x ⊆ e '' closedBall 0 1 := by
    rintro _ ⟨t, rfl⟩
    have hper : Function.Periodic Q.x Q.T := fun τ => Q.periodic τ
    obtain ⟨t', ht', htt⟩ := hper.exists_mem_Ico₀ Q.T_pos t
    rw [htt]
    have hiv := intermediate_value_Icc (zero_le_one' ℝ) hSc.continuousOn
    rw [hS0] at hiv
    obtain ⟨s, hs, hst⟩ := hiv ⟨ht'.1, ht'.2.le⟩
    refine ⟨c s, (hcb s).1, ?_⟩
    rw [← (hcb s).2, ← hbw s, ← hst]
    exact hqS s hs
  have hrange := huniq Q hQr
  have hmem0 : w (ccwLoop 1 0) ∈ Set.range P.x := by
    rw [← hrange]; exact ⟨0, hΦ0 _⟩
  -- confinement
  have hflowr : ∀ t x, x ∈ Set.range P.x → Φ t x ∈ Set.range P.x := by
    rintro t _ ⟨τ, rfl⟩
    exact ⟨τ + t, (hor P t τ).symm⟩
  have hin : ∀ z ∈ T, w z ∈ Set.range P.x := by
    intro z hz
    have := hTc.induction₂ (fun x y => w x ∈ Set.range P.x ↔ w y ∈ Set.range P.x)
      (fun x hx => by
        obtain ⟨g, -, -, hg⟩ := hlift x hx
        filter_upwards [hg] with y hy
        rw [hy]
        refine ⟨hflowr _ _, fun h => ?_⟩
        have := hflowr (-(g y)) _ h
        rwa [hΦa, neg_add_cancel, hΦ0] at this)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (hccT 0) hz
    exact this.1 hmem0
  -- the holomorphic coordinate
  have hτ : ∀ z, ∃ τ, z ∈ T → P.x τ = w z := fun z => by
    by_cases hz : z ∈ T
    · obtain ⟨τ, h⟩ := hin z hz; exact ⟨τ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose tt htt using hτ
  set C : ℂ := ((2 * π / P.T : ℝ) : ℂ) with hC
  have hTp := P.T_pos
  set F : ℂ → ℂ := fun z => if z ∈ Γ then 0 else Complex.exp (C * (a z + tt z * Complex.I)) with hF
  have hFT : ∀ z ∈ T, F z = Complex.exp (C * (a z + tt z * Complex.I)) := fun z hz => by
    simp only [hF]; rw [if_neg (fun h => hz.2 (Finset.mem_coe.2 h))]
  have hwell : ∀ (x τ τ' : ℝ), P.x τ = P.x τ' →
      Complex.exp (C * (x + τ * Complex.I)) = Complex.exp (C * (x + τ' * Complex.I)) := by
    intro x τ τ' h
    obtain ⟨k, hk⟩ := zcy_prime H Φ hor P hP τ τ' h
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    have : (P.T : ℂ) ≠ 0 := by exact_mod_cast hTp.ne'
    rw [hk, hC]; push_cast; field_simp; ring
  have hFn : ∀ z ∈ T, ‖F z‖ = Real.exp (2 * π / P.T * a z) := fun z hz => by
    rw [hFT z hz, Complex.norm_exp, hC]; simp
  have hvF : ∀ z ∈ T, v z = trivialCylinder P (F z) := fun z hz => by
    rw [hFT z hz, zcy_trivCyl, htt z hz, hvw z hz]
  have hFloc : ∀ z₁ ∈ T, ∃ g : ℂ → ℝ, g z₁ = 0 ∧
      HasFDerivWithinAt g ((liouvilleCLM (w z₁)).comp (D z₁)) T z₁ ∧
      F =ᶠ[𝓝[T] z₁] fun z => Complex.exp (C * (a z + (tt z₁ + g z : ℝ) * Complex.I)) := by
    intro z₁ hz₁
    obtain ⟨g, hg0, hgd, hg⟩ := hlift z₁ hz₁
    refine ⟨g, hg0, hgd, ?_⟩
    filter_upwards [hg, self_mem_nhdsWithin] with z hz hzT
    rw [hFT z hzT]
    refine hwell _ _ _ ?_
    rw [htt z hzT, hz, ← hor P, htt z₁ hz₁]
  have hFcT : ContinuousOn F T := by
    intro z₁ hz₁
    obtain ⟨g, hg0, hgd, hg⟩ := hFloc z₁ hz₁
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hg (hg.self_of_nhdsWithin hz₁)
    refine Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul (ContinuousWithinAt.add ?_ (ContinuousWithinAt.mul ?_
        continuousWithinAt_const)))
    · exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (haT.continuousOn z₁ hz₁)
    · exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.add hgd.continuousWithinAt)
  have hFd : DifferentiableOn ℂ F U := by
    intro z₁ hz₁
    have hz₁T := hUT hz₁
    have hTn : T ∈ 𝓝 z₁ := mem_of_superset (hUo.mem_nhds hz₁) hUT
    obtain ⟨g, hg0, hgd, hg⟩ := hFloc z₁ hz₁T
    rw [nhdsWithin_eq_nhds.2 hTn] at hg
    have hgd' := hgd.hasFDerivAt hTn
    have had : HasFDerivAt a (fderiv ℝ a z₁) z₁ :=
      ((haT.contDiffAt hTn).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨hcr1, hcr2, -⟩ := crEquations_aCoord_proj H hH J hJ v z₁ (hhol z₁ hz₁).1
      (hv0 z₁ hz₁T) (hhol z₁ hz₁).2
    set l1 : ℝ := liouville (w z₁) (fderiv ℝ w z₁ 1) with hl1
    set lI : ℝ := liouville (w z₁) (fderiv ℝ w z₁ Complex.I) with hlI
    have h1 : fderiv ℝ a z₁ 1 = lI := hcr1
    have h2 : fderiv ℝ a z₁ Complex.I = -l1 := hcr2
    have hsum := (Complex.ofRealCLM.hasFDerivAt.comp z₁ had).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z₁ (hgd'.const_add (tt z₁))).mul_const Complex.I)
    have hcd : HasFDerivAt (fun z => (a z : ℂ) + ((tt z₁ + g z : ℝ) : ℂ) * Complex.I)
        (ContinuousLinearMap.toSpanSingleton ℂ ((lI : ℂ) + l1 * Complex.I)) z₁ := by
      refine hasFDerivAt_of_restrictScalars ℝ hsum ?_
      ext h
      have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by simp [Complex.re_add_im]
      have e1 : fderiv ℝ a z₁ h = h.re * lI - h.im * l1 := by
        conv_lhs => rw [hh, map_add, map_smul, map_smul, h1, h2]
        simp only [smul_eq_mul]; ring
      have e2 : liouvilleCLM (w z₁) (D z₁ h) = h.re * l1 + h.im * lI := by
        rw [hDU z₁ hz₁]
        conv_lhs => rw [hh, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
          zcy_liouvilleCLM_apply, zcy_liouvilleCLM_apply]
        simp only [smul_eq_mul, hl1, hlI]
      simp [e1, e2, ContinuousLinearMap.toSpanSingleton_apply]
      apply Complex.ext <;> simp <;> ring
    exact (((hcd.differentiableAt.const_mul C).cexp).congr_of_eventuallyEq
      hg).differentiableWithinAt
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, F z = 0 ↔ z ∈ Γ := by
    intro z hz
    constructor
    · intro h
      by_contra hzΓ
      rw [hFT z ⟨hz, fun h => hzΓ (Finset.mem_coe.1 h)⟩] at h
      exact Complex.exp_ne_zero _ h
    · intro h; simp only [hF]; rw [if_pos h]
  have hFc : ContinuousOn F (closedBall 0 1) := by
    intro z hz
    by_cases hzΓ : z ∈ Γ
    · have hz0 : F z = 0 := (hF0 z hz).2 hzΓ
      have hlim : Tendsto (fun y => Real.exp (2 * π / P.T * a y)) (𝓝[≠] z) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((hbot z hzΓ).const_mul_atBot (by positivity))
      have hle : ∀ y, ‖F y‖ ≤ Real.exp (2 * π / P.T * a y) := fun y => by
        by_cases hy : y ∈ Γ
        · simp only [hF]; rw [if_pos hy, norm_zero]; positivity
        · simp only [hF]; rw [if_neg hy, Complex.norm_exp, hC]; simp
      have h3 : ContinuousAt F z := by
        rw [continuousAt_iff_punctured_nhds, hz0]
        exact squeeze_zero_norm hle hlim
      exact h3.continuousWithinAt
    · have hzT : z ∈ T := ⟨hz, fun h => hzΓ (Finset.mem_coe.1 h)⟩
      refine (hFcT z hzT).mono_of_mem_nhdsWithin ?_
      exact inter_mem_nhdsWithin _ (hΓc.mem_nhds hzT.2)
  have hF1 : ∀ t, ‖F (ccwLoop 1 t)‖ = 1 := fun t => by
    rw [hFn _ (hccT t), hba t]; simp
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, ccwLoop 1 t = z := by
    intro z hz
    refine ⟨Complex.arg z / (2 * π), ?_⟩
    have hn : ‖z‖ = 1 := by simpa using hz
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    unfold ccwLoop
    rw [mul_div_cancel₀ _ (by positivity), ← hn]
    exact h1
  -- the degree
  obtain ⟨pr, hprs, -, hpr⟩ := exists_contDiff_hasCompactSupport_leftInverse_of_injOn e hes
    (closedBall 0 1) (isCompact_closedBall _ _) (hei.mono hKρ) fun z hz => hed z (hKρ hz)
  have hxc : Continuous P.x := continuous_iff_continuousAt.2 fun τ => (P.hasDerivAt τ).continuousAt
  obtain ⟨k, hk⟩ := exists_hasLoopWind (fun t => pr (P.x (P.T * t)) - z₀)
    ((hprs.continuous.comp (hxc.comp (continuous_const.mul continuous_id))).sub continuous_const)
    (fun t => by simp only [mul_add, mul_one, P.periodic])
    (fun t => by
      have h1 : P.x (P.T * t) ∈ e '' sphere 0 1 := by rw [hesph]; exact ⟨_, rfl⟩
      obtain ⟨y, hy, hye⟩ := h1
      rw [← hye, hpr y (sphere_subset_closedBall hy)]
      intro h
      have h2 := hell.1
      rw [← sub_eq_zero.1 h, mem_ball] at h2
      rw [mem_sphere] at hy
      linarith)
  obtain ⟨N, hN⟩ := exists_hasLoopWind (fun t => F (ccwLoop 1 t)) (hFc.comp_continuous hccc
    fun t => (hccT t).1) (fun t => by simp only [zcy_ccw_periodic 1 t])
    (fun t h => by have := hF1 t; rw [h, norm_zero] at this; exact zero_ne_one this)
  have hkN : k * N = 1 := by
    refine zcy_wind_mul hk hN hF1 _ (fun t s hs => ?_) hcw
    have h1 : F (ccwLoop 1 t) = Complex.exp (C * ((0 : ℝ) + (P.T * s : ℝ) * Complex.I)) := by
      have : (P.T : ℂ) ≠ 0 := by exact_mod_cast hTp.ne'
      rw [hs, hC]; congr 1; push_cast; field_simp; ring
    have h2 : e (c t) = P.x (P.T * s) := by
      rw [← (hcb t).2, hvF _ (hccT t), h1, zcy_trivCyl]; simp
    rw [← h2, hpr _ (hcb t).1]
  obtain ⟨b, α, hb, hΓb, hinv⟩ := zcy_blaschke F Γ hΓ hFc hFd
    (fun z hz => by obtain ⟨t, rfl⟩ := hsph z hz; exact hF1 t) hF0 ⟨k, N, hkN, hN⟩
  refine ⟨b, α, hb, hΓb, fun z hz hz0 => ?_⟩
  obtain ⟨-, -, himg, -, -⟩ := mobius_disk_automorphism b hb α _ fun _ => rfl
  have h1 := himg ▸ Set.mem_image_of_mem
    (fun z => Complex.exp (α * Complex.I) * ((z - b) / (1 - (starRingEnd ℂ) b * z))) hz
  have h2 := hinv z hz
  rw [hvF _ ⟨h1, fun h => hz0 ?_⟩, h2]
  rw [← h2]
  exact (hF0 _ h1).2 (Finset.mem_coe.1 h)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧ (Γ : Set ℂ) = {-(Complex.exp (α * Complex.I) * a)} ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 →
        v (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) =
          trivialCylinder P z :=
  FiniteEnergyPlane.exists_comp_mobius_eq_trivialCylinder_of_dlambdaEnergy_eq_zero_aux H hH J hJ P hP e z₀ he Γ v hv hends hzero

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Lemma 3.4; Hryniewicz (2014), § 3.2. Let `e` be a special
spanning disk for the prime orbit `P`, and let `v` be a finite-energy punctured `J̃`-holomorphic disk with boundary
loop in `e` of the closed unit disk, winding once around `e z₀`, all of whose punctures are negative and
nondegenerate. If `∫ v*dλ = 0`, then `v` is the trivial half-cylinder over `P` up to an automorphism of the unit
disk: there are `|a| < 1` and `α ∈ ℝ` such that, with `φ(z) = e^{iα} (z - a) / (1 - ā z)`, the only puncture of `v`
is `φ(0) = -e^{iα} a`, and `v ∘ φ = trivialCylinder P` on the closed unit disk minus `0`. -/
theorem exists_comp_mobius_eq_trivialCylinder_of_dlambdaEnergy_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ (a : ℂ) (α : ℝ), ‖a‖ < 1 ∧ (Γ : Set ℂ) = {-(Complex.exp (α * Complex.I) * a)} ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 →
        v (Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z))) =
          trivialCylinder P z := by
  first
  | exact _root_.solution H hH J hJ P hP e z₀ he Γ v hv hends hzero
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
