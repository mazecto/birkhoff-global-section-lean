import Definitions.Def_FiniteEnergyPlane_Winding
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le
import Theorems.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reflect_of_norm_dbar_le
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind_of_lipschitzOnWith_norm_dbar_le
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_annulus_eq_add_sum
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_eq_sum
import Theorems.Thm_FiniteEnergyPlane_exists_hasLoopWind_of_norm_dbar_le
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_conj
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_unique
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.LeftRightNhds

section




/-! Elementary identities for the glue of `disk_riemannHilbert_eq_zero_of_zeros`. -/

namespace FiniteEnergyPlane

open Metric Set Complex
open scoped Real

private theorem rhu_norm_ccwLoop (R t : ℝ) (hR : 0 ≤ R) : ‖ccwLoop R t‖ = R := by
  simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem rhu_phase_ccwLoop (φ : ℝ → ℂ) (hper : Function.Periodic φ 1) (R : ℝ) (hR : 0 < R)
    (t : ℝ) : φ (arg (ccwLoop R t) / (2 * π)) = φ t := by
  simp only [ccwLoop]
  rw [arg_real_mul _ hR, arg_exp_mul_I]
  have h := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (2 * π * t)
  set n := toIocDiv Real.two_pi_pos (-π) (2 * π * t)
  have : toIocMod Real.two_pi_pos (-π) (2 * π * t) / (2 * π) = t - n * 1 := by
    have hpi : (2 * π) ≠ 0 := by positivity
    rw [zsmul_eq_mul] at h
    field_simp
    linarith
  rw [this, hper.sub_int_mul_eq]

private theorem rhu_inv_conj_eq (z : ℂ) : (starRingEnd ℂ z)⁻¹ = ((normSq z)⁻¹ : ℝ) * z := by
  rw [inv_def, Complex.conj_conj, normSq_conj, mul_comm]

private theorem rhu_norm_inv_conj (z : ℂ) : ‖(starRingEnd ℂ z)⁻¹‖ = ‖z‖⁻¹ := by
  rw [norm_inv, Complex.norm_conj]

private theorem rhu_inv_conj_inv_conj (z : ℂ) : (starRingEnd ℂ (starRingEnd ℂ z)⁻¹)⁻¹ = z := by
  rw [map_inv₀, Complex.conj_conj, inv_inv]

private theorem rhu_inv_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ z)⁻¹ = z := by
  rw [rhu_inv_conj_eq, normSq_eq_norm_sq, hz]; simp

private theorem rhu_arg_inv_conj (z : ℂ) (hz : z ≠ 0) : arg (starRingEnd ℂ z)⁻¹ = arg z := by
  rw [rhu_inv_conj_eq, arg_real_mul _ (inv_pos.2 (normSq_pos.2 hz))]

private theorem rhu_inv_conj_ccwLoop (b t : ℝ) (hb : 0 < b) :
    (starRingEnd ℂ (ccwLoop b t))⁻¹ = ccwLoop b⁻¹ t := by
  have h0 : ccwLoop b t ≠ 0 := by
    intro h; have := rhu_norm_ccwLoop b t hb.le; rw [h, norm_zero] at this; linarith
  rw [rhu_inv_conj_eq, normSq_eq_norm_sq, rhu_norm_ccwLoop b t hb.le]
  simp only [ccwLoop]
  push_cast
  field_simp

end FiniteEnergyPlane

/-! # Zero count on a punctured disk with real boundary values -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff NNReal Real

/-- An open ball of `ℂ` minus a countable set is preconnected. -/
private theorem kzc_isPreconnected_ball_diff {s : Set ℂ} (hs : s.Countable) :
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

private theorem kzc_exists_ball {f : ℂ → ℂ} {p : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 p)
    (h : ∀ᶠ y in 𝓝[≠] p, f y ≠ 0) :
    ∃ ε > (0 : ℝ), ball p ε ⊆ V ∧ ∀ y ∈ ball p ε, y ≠ p → f y ≠ 0 := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem hV h)
  exact ⟨ε, hε, fun y hy => (hεs hy).1, fun y hy hyp => (hεs hy).2 hyp⟩

/-- Every point near `w₀` lies on a small circle around `w₀`. -/
private theorem kzc_exists_ccwLoop {w₀ y : ℂ} (hy : y ≠ w₀) : ∃ t, w₀ + ccwLoop ‖y - w₀‖ t = y := by
  refine ⟨arg (y - w₀) / (2 * π), ?_⟩
  have h2 : (2 * π * (arg (y - w₀) / (2 * π)) : ℝ) = arg (y - w₀) := by
    field_simp
  simp only [ccwLoop]
  rw [h2, Complex.norm_mul_exp_arg_mul_I]
  ring

private theorem eq_zero_of_sphere_zero_of_sum_hasLoopWind_nonneg_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hfs : ContDiffOn ℝ ∞ f (ball 0 1 \ (Γ₀ : Set ℂ)))
    (hM : ∀ z₀ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ ρ > (0 : ℝ), ∃ M : ℝ,
      ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∩ ball z₀ ρ,
        ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ ≤ M * ‖f z‖)
    (hreal : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) (m : ℂ → ℤ)
    (hm : ∀ w₀ ∈ Γ₀, ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => f (w₀ + ccwLoop ρ t)) (m w₀))
    (hsum : 0 ≤ ∑ w₀ ∈ Γ₀, m w₀) (z₁ : ℂ) (hz₁ : z₁ ∈ sphere (0 : ℂ) 1) (hfz : f z₁ = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), f z = 0 := by
  classical
  set D : Set ℂ := ball 0 1 \ (Γ₀ : Set ℂ) with hD
  have hDo : IsOpen D := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hDc : IsPreconnected D := kzc_isPreconnected_ball_diff Γ₀.finite_toSet.countable
  have hDs : D ⊆ closedBall 0 1 \ (Γ₀ : Set ℂ) := diff_subset_diff_left ball_subset_closedBall
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) := fun z hz h => by
    have h1 := mem_ball_zero_iff.1 (hΓ₀ h)
    have h2 : ‖z‖ = 1 := by simpa using hz
    linarith
  -- points of `D` near a boundary point
  have hin : ∀ p ∈ sphere (0 : ℂ) 1, ∀ ε > (0 : ℝ), ∃ y ∈ D, y ∈ ball p ε := by
    intro p hp ε hε
    have hpn : ‖p‖ = 1 := by simpa using hp
    have hcl : p ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; simp [hpn]
    have hV : ball p ε ∩ (Γ₀ : Set ℂ)ᶜ ∈ 𝓝 p :=
      inter_mem (ball_mem_nhds p hε) (Γ₀.finite_toSet.isClosed.isOpen_compl.mem_nhds (hsph p hp))
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hcl _ hV
    exact ⟨y, ⟨hy2, hy1.2⟩, hy1.1⟩
  rcases eq_zero_or_eventually_ne_zero_of_locally_norm_dbar_le f D hDo hDc hfs
      (fun z₀ hz₀ => hM z₀ (hDs hz₀)) with h0 | hiso
  · intro z hz
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h1 | h1
    · exact h0 z ⟨mem_ball_zero_iff.2 h1, hz.2⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := by simpa using h1
      have hcl : z ∈ closure D := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨y, hy, hyε⟩ := hin z hzs ε hε
        exact ⟨y, hy, by rw [dist_comm]; exact hyε⟩
      exact closure_minimal (s := f '' D) (t := {0}) (by rintro _ ⟨y, hy, rfl⟩; exact h0 y hy)
        isClosed_singleton (((hf.continuousOn z hz).mono hDs).mem_closure_image hcl)
  exfalso
  set σ : ℂ → ℂ := fun z => (starRingEnd ℂ z)⁻¹ with hσ
  have hσn : ∀ z, ‖σ z‖ = ‖z‖⁻¹ := rhu_norm_inv_conj
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ,
      G = fun z => if ‖z‖ ≤ 1 then f z else starRingEnd ℂ (f (starRingEnd ℂ z)⁻¹) := ⟨_, rfl⟩
  have hGin : ∀ z, ‖z‖ ≤ 1 → G z = f z := fun z hz => by simp [hGdef, hz]
  have hGout : ∀ z, 1 < ‖z‖ → G z = starRingEnd ℂ (f (σ z)) := fun z hz => by
    simp [hGdef, not_le.2 hz, hσ]
  have hfcont : ∀ z ∈ D, ContinuousAt f z := fun z hz =>
    hfs.continuousOn.continuousAt (hDo.mem_nhds hz)
  ------------------------------------------------------------------------------------------
  -- boundary points
  have hbdry : ∀ p ∈ sphere (0 : ℂ) 1, ∃ ρ > (0 : ℝ), ContinuousOn G (ball p ρ) ∧
      (G p = 0 → ∃ n : ℕ, 1 ≤ n ∧ ∃ r > (0 : ℝ), (∀ z ∈ ball p r, z ≠ p → G z ≠ 0) ∧
        ∀ ρ' ∈ Ioo 0 r, HasLoopWind (fun t => G (p + ccwLoop ρ' t)) n) := by
    intro p hp
    have hpn : ‖p‖ = 1 := by simpa using hp
    obtain ⟨ρ₁, hρ₁, C, hC⟩ := hM p ⟨by simp [hpn], hsph p hp⟩
    obtain ⟨ρ₂, hρ₂, hρ₂s⟩ := Metric.isOpen_iff.1 Γ₀.finite_toSet.isClosed.isOpen_compl p (hsph p hp)
    have hmin : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
    have hb2 : ∀ z ∈ ball p (min ρ₁ ρ₂), z ∉ (Γ₀ : Set ℂ) := fun z hz =>
      hρ₂s (ball_subset_ball (min_le_right _ _) hz)
    obtain ⟨ρ, hρ, K, M', hlip, hM'⟩ := exists_lipschitzOnWith_reflect_of_norm_dbar_le f p hp
      (min ρ₁ ρ₂) hmin (hf.mono fun z hz => ⟨hz.1, hb2 z hz.2⟩) C
      (fun z hz => hC z ⟨⟨hz.1, hb2 z hz.2⟩, ball_subset_ball (min_le_left _ _) hz.2⟩)
      (fun z hz => hreal z hz.1)
    rw [← hGdef] at hlip hM'
    refine ⟨ρ, hρ, hlip.continuousOn, fun hG₁ => ?_⟩
    have hfreq : ∃ᶠ z in 𝓝 p, G z ≠ 0 := by
      by_contra hne
      rw [Filter.not_frequently] at hne
      simp only [not_not] at hne
      obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff_ball.1 hne
      obtain ⟨y, hyD, hyε⟩ := hin p hp ε hε
      have hzy : ∀ᶠ x in 𝓝 y, f x = 0 := by
        filter_upwards [inter_mem (isOpen_ball.mem_nhds hyε) (isOpen_ball.mem_nhds hyD.1)] with x hx
        have h := hεG x hx.1
        rwa [hGin x (le_of_lt (mem_ball_zero_iff.1 hx.2))] at h
      obtain ⟨x, h1, h2⟩ := ((hiso y hyD).and (hzy.filter_mono nhdsWithin_le_nhds)).exists
      exact h1 h2
    obtain ⟨n, hn, r, hr, -, hisoG, hwind⟩ :=
      exists_hasLoopWind_of_lipschitzOnWith_norm_dbar_le G p ρ hρ K hlip M' hM' hG₁ hfreq
    exact ⟨n, hn, r, hr, hisoG, hwind⟩
  ------------------------------------------------------------------------------------------
  -- zeros are isolated on the closed disk, hence finite
  have hisoW : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ ε > (0 : ℝ),
      ∀ y ∈ ball z ε ∩ (closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)), y ≠ z → f y ≠ 0 := by
    intro z hz
    by_cases hzΓ : z ∈ (Γ₀ : Set ℂ)
    · obtain ⟨r, hr, hw⟩ := hm z hzΓ
      refine ⟨r, hr, fun y hy hyz => ?_⟩
      obtain ⟨t, ht⟩ := kzc_exists_ccwLoop hyz
      have h1 : ‖y - z‖ ∈ Ioo 0 r := ⟨norm_pos_iff.2 (sub_ne_zero.2 hyz), by
        have := hy.1; rwa [mem_ball, dist_eq_norm] at this⟩
      have h2 := (hw _ h1).2.2.1 t
      simpa only [ht] using h2
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz1 | hz1
    · obtain ⟨ε, hε, -, hε'⟩ := kzc_exists_ball (f := f) univ_mem
        (hiso z ⟨mem_ball_zero_iff.2 hz1, hzΓ⟩)
      exact ⟨ε, hε, fun y hy hyz => hε' y hy.1 hyz⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := by simpa using hz1
      by_cases hwz : f z = 0
      · obtain ⟨ρ, hρ, -, hG⟩ := hbdry z hzs
        obtain ⟨n, -, r, hr, hisoG, -⟩ := hG (by rw [hGin z hz1.le]; exact hwz)
        refine ⟨r, hr, fun y hy hyz h => hisoG y hy.1 hyz ?_⟩
        rw [hGin y (mem_closedBall_zero_iff.1 hy.2.1)]; exact h
      · have := (hf.continuousOn z ⟨hz, hzΓ⟩).eventually_ne hwz
        obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 this
        exact ⟨ε, hε, fun y hy _ => hεs hy⟩
  have hZf : {z | z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧ f z = 0}.Finite := by
    choose! ε hε hεs using hisoW
    obtain ⟨t, ht, hcov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_nhds_subcover
      (fun z => ball z (ε z)) (fun z hz => ball_mem_nhds z (hε z hz))
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcov hy.1.1)
    by_contra hyt
    have hne : y ≠ z := fun h => hyt (h ▸ hzt)
    exact hεs z (ht z hzt) y ⟨hyz, hy.1⟩ hne hy.2
  set ZF : Finset ℂ := hZf.toFinset with hZF
  have hmemZF : ∀ z, z ∈ ZF ↔ (‖z‖ ≤ 1 ∧ z ∉ (Γ₀ : Set ℂ)) ∧ f z = 0 := fun z => by
    simp [hZF]
  set ZI : Finset ℂ := ZF.filter fun z => ‖z‖ < 1 with hZI
  -- a radius beyond all punctures and all interior zeros
  obtain ⟨a, haP, ha0, ha1⟩ : ∃ a : ℝ, (∀ z ∈ Γ₀ ∪ ZI, ‖z‖ < a) ∧ 0 < a ∧ a < 1 := by
    have h1 : ∀ᶠ a in 𝓝[<] (1 : ℝ), ∀ z ∈ Γ₀ ∪ ZI, ‖z‖ < a := by
      rw [Filter.eventually_all_finset]
      intro z hz
      have : ‖z‖ < 1 := by
        rcases Finset.mem_union.1 hz with hz | hz
        · exact mem_ball_zero_iff.1 (hΓ₀ hz)
        · exact (Finset.mem_filter.1 hz).2
      exact (lt_mem_nhds this).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < a :=
      (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨a, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨a, h1, h2, h3⟩
  have hann0 : ∀ z, a ≤ ‖z‖ → ‖z‖ < 1 → z ∈ D ∧ f z ≠ 0 := by
    intro z hza hz1
    have hzΓ : z ∉ (Γ₀ : Set ℂ) := fun h => by
      have := haP z (Finset.mem_union_left _ h); linarith
    refine ⟨⟨mem_ball_zero_iff.2 hz1, hzΓ⟩, fun h => ?_⟩
    have := haP z (Finset.mem_union_right _ (Finset.mem_filter.2
      ⟨(hmemZF z).2 ⟨⟨hz1.le, hzΓ⟩, h⟩, hz1⟩))
    linarith
  ------------------------------------------------------------------------------------------
  -- the winding on the circle of radius `a`
  have hwint : ∀ p ∈ ZI, ∃ n : ℕ, 1 ≤ n ∧ ∃ r > (0 : ℝ),
      ∀ ρ ∈ Ioo 0 r, HasLoopWind (fun t => f (p + ccwLoop ρ t)) n := by
    intro p hp
    obtain ⟨hpZ, hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨-, hpΓ⟩, hp0⟩ := (hmemZF p).1 hpZ
    have hpD : p ∈ D := ⟨mem_ball_zero_iff.2 hp1, hpΓ⟩
    obtain ⟨ρ, hρ, M, hρM⟩ := hM p (hDs hpD)
    obtain ⟨ε, hε, hεV, hε'⟩ := kzc_exists_ball
      (inter_mem (hDo.mem_nhds hpD) (ball_mem_nhds p hρ)) (hiso p hpD)
    obtain ⟨n, hn, r, hr, hw'⟩ := exists_hasLoopWind_of_norm_dbar_le f (ball p ε) isOpen_ball
      (hfs.mono fun z hz => (hεV hz).1) M (fun z hz => hρM z (hεV hz)) p
      (mem_ball_self hε) hp0 (fun z hz hz0 => by
        by_contra h; exact hε' z hz h hz0)
    exact ⟨n, hn, r, hr, hw'⟩
  choose! mw hmw1 rw' hrw hmww using hwint
  have hdisj : Disjoint Γ₀ ZI := Finset.disjoint_left.2 fun z h1 h2 =>
    ((hmemZF z).1 (Finset.mem_filter.1 h2).1).1.2 h1
  set idx : ℂ → ℤ := fun p => if p ∈ Γ₀ then m p else (mw p : ℤ) with hidx
  have hWa : HasLoopWind (fun t => f (0 + ccwLoop a t)) (∑ p ∈ Γ₀ ∪ ZI, idx p) := by
    refine hasLoopWind_ccwLoop_eq_sum f (Γ₀ ∪ ZI) 0 a ha0
      (fun p hp => mem_ball_zero_iff.2 (haP p hp)) ?_ ?_ idx ?_
    · refine hf.continuousOn.mono fun z hz => ⟨closedBall_subset_closedBall ha1.le hz.1, fun h => ?_⟩
      exact hz.2 (Finset.mem_coe.2 (Finset.mem_union_left _ h))
    · rintro z ⟨hz, hzP⟩ hwz
      have hza : ‖z‖ ≤ a := mem_closedBall_zero_iff.1 hz
      refine hzP (Finset.mem_coe.2 ?_)
      by_cases hzΓ : z ∈ Γ₀
      · exact Finset.mem_union_left _ hzΓ
      · exact Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨(hmemZF z).2 ⟨⟨by linarith, hzΓ⟩, hwz⟩, by linarith⟩)
    · intro p hp
      by_cases hpΓ : p ∈ Γ₀
      · simp only [hidx, if_pos hpΓ]; exact hm p hpΓ
      · have hpI := (Finset.mem_union.1 hp).resolve_left hpΓ
        simp only [hidx, if_neg hpΓ]
        exact ⟨rw' p, hrw p hpI, hmww p hpI⟩
  set Wa : ℤ := ∑ p ∈ Γ₀ ∪ ZI, idx p with hWadef
  have hWa0 : 0 ≤ Wa := by
    rw [hWadef, Finset.sum_union hdisj]
    have h1 : ∑ p ∈ Γ₀, idx p = ∑ p ∈ Γ₀, m p :=
      Finset.sum_congr rfl fun p hp => by simp only [hidx, if_pos hp]
    have h2 : 0 ≤ ∑ p ∈ ZI, idx p := Finset.sum_nonneg fun p hp => by
      simp only [hidx, if_neg (Finset.disjoint_right.1 hdisj hp)]; positivity
    rw [h1]; linarith
  set b : ℝ := a⁻¹ with hbdef
  have hb1 : 1 < b := by rw [hbdef]; exact one_lt_inv₀ ha0 |>.2 ha1
  have hb0 : 0 < b := by linarith
  have hinner : HasLoopWind (fun t => G (ccwLoop a t)) Wa := by
    have hfun : (fun t => G (ccwLoop a t)) = fun t => f (0 + ccwLoop a t) := by
      funext t
      rw [zero_add, hGin _ (by rw [rhu_norm_ccwLoop a t ha0.le]; exact ha1.le)]
    rw [hfun]; exact hWa
  have houter : HasLoopWind (fun t => G (ccwLoop b t)) (-Wa) := by
    have hfun : (fun t => G (ccwLoop b t)) = fun t => starRingEnd ℂ (f (0 + ccwLoop a t)) := by
      funext t
      rw [hGout _ (by rw [rhu_norm_ccwLoop b t hb0.le]; exact hb1)]
      simp only [hσ]
      rw [rhu_inv_conj_ccwLoop b t hb0, hbdef, inv_inv, zero_add]
    rw [hfun]; exact hasLoopWind_conj hWa
  ------------------------------------------------------------------------------------------
  -- the annulus count
  set PA : Finset ℂ := ZF.filter fun z => ‖z‖ = 1 with hPA
  have hGwind : ∀ p ∈ PA, ∃ n : ℕ, 1 ≤ n ∧ ∃ r > (0 : ℝ),
      ∀ ρ ∈ Ioo 0 r, HasLoopWind (fun t => G (p + ccwLoop ρ t)) n := by
    intro p hp
    obtain ⟨hpZ, hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨ρ, -, -, hG⟩ := hbdry p (by simpa using hp1)
    obtain ⟨n, hn, r, hr, -, hwind⟩ := hG (by rw [hGin p hp1.le]; exact ((hmemZF p).1 hpZ).2)
    exact ⟨n, hn, r, hr, hwind⟩
  choose! mG hmG1 rG hrG hmGw using hGwind
  have hσa : ∀ z, 1 < ‖z‖ → ‖z‖ ≤ b → a ≤ ‖σ z‖ ∧ ‖σ z‖ < 1 := fun z h1 h2 => by
    have hzpos : 0 < ‖z‖ := by linarith
    rw [hσn]
    exact ⟨(le_inv_comm₀ ha0 hzpos).2 h2, inv_lt_one_of_one_lt₀ h1⟩
  have hGcont : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → ContinuousAt G z := by
    intro z hza hzb
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · have : G =ᶠ[𝓝 z] f := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with y hy
        exact hGin y (mem_ball_zero_iff.1 hy).le
      exact (hfcont z (hann0 z hza h).1).congr this.symm
    · obtain ⟨ρ, hρ, hc, -⟩ := hbdry z (by simpa using h)
      exact hc.continuousAt (ball_mem_nhds z hρ)
    · have : G =ᶠ[𝓝 z] fun y => starRingEnd ℂ (f (σ y)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
        exact hGout y hy
      refine ContinuousAt.congr ?_ this.symm
      have hz0 : z ≠ 0 := fun h' => by rw [h', norm_zero] at h; linarith
      have hσc : ContinuousAt σ z :=
        (Complex.continuous_conj.continuousAt).inv₀ (by simpa using hz0)
      obtain ⟨h1, h2⟩ := hσa z h hzb
      exact Complex.continuous_conj.continuousAt.comp
        (ContinuousAt.comp (g := f) (hfcont (σ z) (hann0 _ h1 h2).1) hσc)
  have hann := hasLoopWind_ccwLoop_annulus_eq_add_sum G PA a b ha0 (by linarith)
    (fun p hp => by rw [(Finset.mem_filter.1 hp).2]; exact ⟨ha1, hb1⟩)
    (fun z hz => (hGcont z hz.1.1 hz.1.2).continuousWithinAt)
    (by
      rintro z ⟨⟨hza, hzb⟩, hzP⟩ hGz
      rcases lt_trichotomy ‖z‖ 1 with h | h | h
      · rw [hGin z h.le] at hGz
        exact (hann0 z hza h).2 hGz
      · rw [hGin z h.le] at hGz
        exact hzP (Finset.mem_coe.2 (Finset.mem_filter.2
          ⟨(hmemZF z).2 ⟨⟨h.le, hsph z (by simpa using h)⟩, hGz⟩, h⟩))
      · rw [hGout z h, map_eq_zero] at hGz
        obtain ⟨h1, h2⟩ := hσa z h hzb
        exact (hann0 _ h1 h2).2 hGz)
    Wa hinner (fun p => (mG p : ℤ))
    (fun p hp => ⟨rG p, hrG p hp, fun ρ hρ => hmGw p hp ρ hρ⟩)
  have heqW := hasLoopWind_unique houter hann
  have hz₁n : ‖z₁‖ = 1 := by simpa using hz₁
  have hz₁P : z₁ ∈ PA := Finset.mem_filter.2
    ⟨(hmemZF z₁).2 ⟨⟨hz₁n.le, hsph z₁ hz₁⟩, hfz⟩, hz₁n⟩
  have hpos : (1 : ℤ) ≤ ∑ p ∈ PA, (mG p : ℤ) := by
    have h1 : (mG z₁ : ℤ) ≤ ∑ p ∈ PA, (mG p : ℤ) :=
      Finset.single_le_sum (f := fun p => (mG p : ℤ)) (fun p _ => by positivity) hz₁P
    have h2 : (1 : ℤ) ≤ mG z₁ := by exact_mod_cast hmG1 z₁ hz₁P
    linarith
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hfs : ContDiffOn ℝ ∞ f (ball 0 1 \ (Γ₀ : Set ℂ)))
    (hM : ∀ z₀ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ ρ > (0 : ℝ), ∃ M : ℝ,
      ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∩ ball z₀ ρ,
        ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ ≤ M * ‖f z‖)
    (hreal : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) (m : ℂ → ℤ)
    (hm : ∀ w₀ ∈ Γ₀, ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => f (w₀ + ccwLoop ρ t)) (m w₀))
    (hsum : 0 ≤ ∑ w₀ ∈ Γ₀, m w₀) (z₁ : ℂ) (hz₁ : z₁ ∈ sphere (0 : ℂ) 1) (hfz : f z₁ = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), f z = 0 :=
  eq_zero_of_sphere_zero_of_sum_hasLoopWind_nonneg_aux Γ₀ hΓ₀ f hf hfs hM hreal m hm hsum z₁ hz₁ hfz

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `Γ₀` be a finite subset of the open unit disk and `f` a function on the closed unit disk minus
`Γ₀`, `C¹` up to the unit circle, smooth inside and real on the unit circle, with
`|∂ₛf + i ∂ₜf| ≤ M |f|` near every point. Suppose that `f` has winding number `m w₀` along the small
counterclockwise circles around each `w₀ ∈ Γ₀`, with `∑ m w₀ ≥ 0`. If `f` vanishes at a point of the unit
circle, then `f` vanishes identically. -/
theorem eq_zero_of_sphere_zero_of_sum_hasLoopWind_nonneg (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hfs : ContDiffOn ℝ ∞ f (ball 0 1 \ (Γ₀ : Set ℂ)))
    (hM : ∀ z₀ ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ ρ > (0 : ℝ), ∃ M : ℝ,
      ∀ z ∈ (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∩ ball z₀ ρ,
        ‖fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I‖ ≤ M * ‖f z‖)
    (hreal : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) (m : ℂ → ℤ)
    (hm : ∀ w₀ ∈ Γ₀, ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r,
      HasLoopWind (fun t => f (w₀ + ccwLoop ρ t)) (m w₀))
    (hsum : 0 ≤ ∑ w₀ ∈ Γ₀, m w₀) (z₁ : ℂ) (hz₁ : z₁ ∈ sphere (0 : ℂ) 1) (hfz : f z₁ = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), f z = 0 := by
  first
  | exact _root_.solution Γ₀ hΓ₀ f hf hfs hM hreal m hm hsum z₁ hz₁ hfz
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
