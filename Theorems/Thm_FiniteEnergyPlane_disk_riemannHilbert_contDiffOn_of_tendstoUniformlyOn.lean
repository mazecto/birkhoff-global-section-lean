import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow
import Theorems.Thm_FiniteEnergyPlane_disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn
import Theorems.Thm_FiniteEnergyPlane_exists_gauge_of_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma regm_conj_ccwLoop (t : ℝ) : starRingEnd ℂ (ccwLoop 1 t) = (ccwLoop 1 t)⁻¹ := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Gauge with an integer power. -/
private lemma regm_gauge (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ) (hk : HasLoopWind φ k) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ≠ 0) ∧
      ∀ t : ℝ, ∃ s : ℝ, φ t = s • (g (ccwLoop 1 t) * ccwLoop 1 t ^ k) := by
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    obtain ⟨g, hg, hg0, hgφ⟩ := exists_gauge_of_hasLoopWind φ hφ n hk
    refine ⟨g, hg, hg0, fun t => ?_⟩
    obtain ⟨s, -, hs⟩ := hgφ t
    exact ⟨s, by rw [hs, zpow_natCast]⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk0.le)
    have hk' : HasLoopWind (fun t => starRingEnd ℂ (φ t)) (n : ℕ) := by
      rw [← hn]; exact hasLoopWind_conj hk
    have hφ' : ContDiff ℝ ∞ (fun t => starRingEnd ℂ (φ t)) :=
      Complex.conjCLE.contDiff.comp hφ
    obtain ⟨g, hg, hg0, hgφ⟩ := exists_gauge_of_hasLoopWind _ hφ' n hk'
    refine ⟨fun z => starRingEnd ℂ (g z), Complex.conjCLE.contDiff.comp hg,
      fun z => by simpa using hg0 z, fun t => ?_⟩
    obtain ⟨s, -, hs⟩ := hgφ t
    refine ⟨s, ?_⟩
    have h1 : φ t = starRingEnd ℂ (starRingEnd ℂ (φ t)) := by simp
    have hkn : k = -(n : ℤ) := by omega
    rw [h1, hs, hkn, zpow_neg, zpow_natCast]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, map_pow, regm_conj_ccwLoop,
      inv_pow]

private theorem disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
  -- the equation, from interior regularity
  have hint := disk_dbar_contDiffOn_ball_of_tendstoLocallyUniformlyOn A
    (hA.mono ball_subset_closedBall) p hp f (hf.mono ball_subset_closedBall) w
    (fun n => (hw n).mono ball_subset_closedBall) hres v
    (hv.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  refine ⟨?_, hint.2⟩
  -- gauge
  obtain ⟨g, hg, hg0, hgφ⟩ := regm_gauge φ hφ k hk
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℂ, h = fun z => (g z)⁻¹ := ⟨_, rfl⟩
  have hh : ContDiff ℝ ∞ h := by rw [hhdef]; exact hg.inv hg0
  have hgh : ∀ z, g z * h z = 1 := fun z => by rw [hhdef]; exact mul_inv_cancel₀ (hg0 z)
  obtain ⟨dh, hdhdef⟩ : ∃ dh : ℂ → ℂ, dh = fun z => ds h z + Complex.I * dt h z := ⟨_, rfl⟩
  have hfh : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have hdh : ContDiff ℝ ∞ dh := by
    rw [hdhdef]
    exact (hfh.clm_apply contDiff_const).add (contDiff_const.mul (hfh.clm_apply contDiff_const))
  obtain ⟨A', hA'def⟩ : ∃ A' : ℂ → ℂ →L[ℝ] ℂ, A' = fun z =>
      (h z) • ((A z).comp ((g z) • ContinuousLinearMap.id ℝ ℂ)) -
        (dh z * g z) • ContinuousLinearMap.id ℝ ℂ := ⟨_, rfl⟩
  have hA'app : ∀ z y, A' z y = h z * A z (g z * y) - dh z * g z * y := by
    intro z y; rw [hA'def]; simp [smul_eq_mul]
  have hA' : ContDiffOn ℝ ∞ A' (closedBall 0 1) := by
    rw [contDiffOn_clm_apply]
    intro y
    simp only [hA'app]
    exact (hh.contDiffOn.mul (hA.clm_apply (hg.contDiffOn.mul contDiffOn_const))).sub
      ((hdh.contDiffOn.mul hg.contDiffOn).mul contDiffOn_const)
  -- bound on h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ ≤ C :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hh.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  set w' : ℕ → ℂ → ℂ := fun n z => h z * w n z with hw'def
  have hw' : ∀ n, ContDiffOn ℝ ∞ (w' n) (closedBall 0 1) := fun n =>
    hh.contDiffOn.mul (hw n)
  have hbd' : ∀ n t, ∃ s : ℝ, w' n (ccwLoop 1 t) = s • ccwLoop 1 t ^ k := by
    intro n t
    obtain ⟨s, hs⟩ := hbd n t
    obtain ⟨s', hs'⟩ := hgφ t
    refine ⟨s * s', ?_⟩
    simp only [hw'def, hs, hs', Complex.real_smul, Complex.ofReal_mul]
    have := hgh (ccwLoop 1 t)
    linear_combination (↑s * ↑s' * ccwLoop 1 t ^ k) * this
  have hpt : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      ds (w' n) z + Complex.I * dt (w' n) z + A' z (w' n z) - h z * f z =
        h z * (ds (w n) z + Complex.I * dt (w n) z + A z (w n z) - f z) := by
    intro n z hz
    have hdw : DifferentiableAt ℝ (w n) z :=
      ((hw n).contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
        ).differentiableAt (by simp)
    have hdh' : DifferentiableAt ℝ h z := hh.contDiffAt.differentiableAt (by simp)
    have hfd : fderiv ℝ (w' n) z = h z • fderiv ℝ (w n) z + w n z • fderiv ℝ h z := by
      simp only [hw'def]; exact fderiv_mul hdh' hdw
    have e1 : ds (w' n) z = h z * ds (w n) z + w n z * ds h z := by
      simp only [ds, hfd]; simp [smul_eq_mul]
    have e2 : dt (w' n) z = h z * dt (w n) z + w n z * dt h z := by
      simp only [dt, hfd]; simp [smul_eq_mul]
    have e3 : A' z (w' n z) = h z * A z (w n z) - dh z * w n z := by
      rw [hA'app]
      have : g z * w' n z = w n z := by
        simp only [hw'def]; rw [← mul_assoc, hgh, one_mul]
      rw [this]
      have : dh z * g z * w' n z = dh z * w n z := by
        simp only [hw'def]; rw [mul_assoc, ← mul_assoc (g z), hgh, one_mul]
      rw [this]
    rw [e1, e2, e3, hdhdef]
    ring
  have hres' : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w' n) ζ + Complex.I * dt (w' n) ζ + A' ζ (w' n ζ) - h ζ * f ζ)
        (ENNReal.ofReal p) (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm
        (fun ζ => ds (w' n) ζ + Complex.I * dt (w' n) ζ + A' ζ (w' n ζ) - h ζ * f ζ)
          (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C.toNNReal • eLpNorm
          (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) := by
      intro n
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ?_ _
      refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun z hz => ?_)
      rw [hpt n z hz, nnnorm_mul]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC z (ball_subset_closedBall hz)).trans (Real.le_coe_toNNReal C)
    have hlim : Tendsto (fun n => (C.toNNReal : ℝ≥0∞) * eLpNorm
        (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hres (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => bot_le)
      (fun n => ?_)
    simpa [ENNReal.smul_def, smul_eq_mul] using hle n
  have hv' : TendstoUniformlyOn w' (fun z => h z * v z) atTop (closedBall 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hv ⊢
    intro ε hε
    filter_upwards [hv (ε / (C + 1)) (by positivity)] with n hn z hz
    have h1 := hn z hz
    rw [dist_eq_norm] at h1 ⊢
    calc ‖h z * v z - w' n z‖ = ‖h z‖ * ‖v z - w n z‖ := by
          rw [← norm_mul]; simp only [hw'def]; ring_nf
      _ ≤ C * (ε / (C + 1)) := mul_le_mul (hC z hz) h1.le (norm_nonneg _) hC0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hfh' : ContDiffOn ℝ ∞ (fun z => h z * f z) (closedBall 0 1) := hh.contDiffOn.mul hf
  have hsm : ContDiffOn ℝ ∞ (fun z => h z * v z) (closedBall 0 1) := by
    rw [contDiffOn_infty]
    intro m
    exact disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_zpow A' hA' k p hp m _
      (hfh'.of_le (by exact_mod_cast le_top)) (hfh'.mono ball_subset_closedBall) w' hw' hbd'
      hres' _ hv'
  refine (hg.contDiffOn.mul hsm).congr (fun z _ => ?_)
  rw [← mul_assoc, hgh, one_mul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ :=
  disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn_aux A hA φ hφ k hk p hp f hf w hw hbd hres v hv

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}`, `A` a smooth real-linear zeroth-order term and `f` a
smooth function on the closed unit disk `D`, and `p > 2`. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ φ(t)` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open disk)
and converge uniformly on `D` to `v`, then `v` is smooth on `D` and `∂ₛv + i ∂ₜv + A v = f` in the
open disk. -/
theorem disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
  first
  | exact _root_.solution A hA φ hφ k hk p hp f hf w hw hbd hres v hv
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
