import Definitions.Def_FiniteEnergyPlane_CylClose
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
import Theorems.Thm_FiniteEnergyPlane_isCompact_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_norm_fderiv_le_mul_gradNorm
import Theorems.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_isOpen
import Theorems.Thm_JHolomorphic_tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_comp_affine

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

namespace CJC

private lemma eq_exp (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J) (hJ : IsCompatibleXiStructure H J)
    {y : V 1} (hy : y ≠ 0) : proj H y ∈ energySurface H ∧ y = Real.exp (2 * aCoord H y) • proj H y :=
  (jtilde_isAlmostComplexOn H hH J hJ).2.2.2.1 y hy

private lemma scale (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J) (hJ : IsCompatibleXiStructure H J)
    {y : V 1} (hy : y ≠ 0) (b : ℝ) : proj H (Real.exp (2 * b) • y) = proj H y ∧
      aCoord H (Real.exp (2 * b) • y) = b + aCoord H y := by
  obtain ⟨h1, h2⟩ := eq_exp H hH J hJ hy
  have hp : proj H (Real.exp (2 * b) • y) = proj H y := by
    have : Real.exp (2 * b) • y = Real.exp (2 * (b + aCoord H y)) • proj H y := by
      conv_lhs => rw [h2]
      rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [this]; exact proj_smul_eq_of_mem_energySurface H hH _ h1 _ (Real.exp_pos _)
  have hy' : Real.exp (2 * b) • y ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hy
  obtain ⟨-, h4⟩ := eq_exp H hH J hJ hy'
  refine ⟨hp, ?_⟩
  have hpn : proj H y ≠ 0 := by
    intro h; rw [h, smul_zero] at h2; exact hy h2
  have h5 : Real.exp (2 * aCoord H (Real.exp (2 * b) • y)) • proj H y =
      Real.exp (2 * (b + aCoord H y)) • proj H y := by
    rw [← hp, ← h4, hp]
    conv_lhs => rw [h2]
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have h6 := Real.exp_injective (smul_left_injective ℝ hpn h5)
  linarith

/-- Convergence of derivatives under a smooth map off the origin. -/
private lemma comp_lim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : V 1 → F) (hg : ∀ y : V 1, y ≠ 0 → ContDiffAt ℝ ∞ g y)
    (f : ℕ → ℂ → V 1) (w : ℂ → V 1) (z : ℂ)
    (hf : ∀ k, DifferentiableAt ℝ (f k) z)
    (hw₀ : w z ≠ 0)
    (hlim : Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z))) :
    Tendsto (fun k => fderiv ℝ (fun y => g (f k y)) z) atTop
      (𝓝 ((fderiv ℝ g (w z)).comp (fderiv ℝ w z))) := by
  have hne : ∀ᶠ k in atTop, f k z ≠ 0 := hlim.eventually (isOpen_ne.mem_nhds hw₀)
  have hP : Tendsto (fun k => fderiv ℝ g (f k z)) atTop (𝓝 (fderiv ℝ g (w z))) :=
    (((hg _ hw₀).fderiv_right (m := 0) (by simp)).continuousAt).tendsto.comp hlim
  refine Tendsto.congr' ?_ ((isBoundedBilinearMap_comp.continuous.tendsto _).comp (hP.prodMk_nhds hdlim))
  filter_upwards [hne] with k hk
  exact (fderiv_comp z ((hg _ hk).differentiableAt (by simp)) (hf k)).symm

/-- The two rescaled maps are uniformly close. -/
private lemma dist_le {a b e M : ℝ} {p q : V 1} (hb : |b| ≤ M) (he : |a - b| ≤ e) (he1 : e ≤ 1)
    (hpq : ‖q - p‖ ≤ e) {R : ℝ} (hR : ‖p‖ ≤ R) :
    ‖Real.exp (2 * a) • q - Real.exp (2 * b) • p‖ ≤ Real.exp (2 * M) * (Real.exp 2 + 2 * Real.exp 2 * R) * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have h1 : Real.exp (2 * a) • q - Real.exp (2 * b) • p =
      Real.exp (2 * b) • (Real.exp (2 * (a - b)) • (q - p) + (Real.exp (2 * (a - b)) - 1) • p) := by
    have : Real.exp (2 * a) = Real.exp (2 * b) * Real.exp (2 * (a - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; module
  have hx : |2 * (a - b)| ≤ 2 * e := by rw [abs_mul]; norm_num; linarith
  have h2 : Real.exp (2 * (a - b)) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith [le_abs_self (2 * (a - b))])
  have h3 : |Real.exp (2 * (a - b)) - 1| ≤ 2 * Real.exp 2 * e := by
    have h4 := Real.add_one_le_exp (2 * (a - b))
    have h5 := Real.add_one_le_exp (-(2 * (a - b)))
    have h6 : Real.exp (2 * (a - b)) * Real.exp (-(2 * (a - b))) = 1 := by rw [← Real.exp_add]; simp
    have h7 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (2 * (a - b))).le
    have h8 : 2 * (a - b) * Real.exp (2 * (a - b)) ≤ 2 * e * Real.exp 2 :=
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h9 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le (2 * (a - b))]
  have hbM : Real.exp (2 * b) ≤ Real.exp (2 * M) := Real.exp_le_exp.2 (by linarith [le_abs_self b])
  rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  refine mul_le_mul hbM ?_ (norm_nonneg _) (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have := mul_le_mul h2 hpq (norm_nonneg _) (Real.exp_pos _).le
  have := mul_le_mul h3 hR (norm_nonneg _) (by positivity)
  nlinarith

/-- Along any sequence of points a subsequence of the weighted derivative differences tends to zero. -/
private lemma core (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure H (Js k))
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (Js k)) (Jtilde H J) {y | y ≠ 0})
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (huJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u)
    (C : ℝ) (hC : ∀ z, (1 + ‖z‖) * gradNorm H u z ≤ C)
    (f : ℕ → ℂ → V 1) (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf0 : ∀ k z, f k z ≠ 0)
    (hfJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H (Js k)) Set.univ (f k))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (ha : ∀ k z, |aCoord H (f k z) - aCoord H (u z)| ≤ e k)
    (hp : ∀ k z, ‖proj H (f k z) - proj H (u z)‖ ≤ e k) (z : ℕ → ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j => (1 + ‖z (φ j)‖) *
      (‖fderiv ℝ (fun w => aCoord H (f (φ j) w)) (z (φ j)) - fderiv ℝ (fun w => aCoord H (u w)) (z (φ j))‖ +
      ‖fderiv ℝ (fun w => proj H (f (φ j) w)) (z (φ j)) - fderiv ℝ (fun w => proj H (u w)) (z (φ j))‖))
      atTop (𝓝 0) := by
  have hAd : ∀ y : V 1, y ≠ 0 → ContDiffAt ℝ ∞ (aCoord H) y := fun y hy => (contDiffAt_aCoord_proj H hH y hy).1
  have hPd : ∀ y : V 1, y ≠ 0 → ContDiffAt ℝ ∞ (proj H) y := fun y hy => (contDiffAt_aCoord_proj H hH y hy).2
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hdu : ∀ w, DifferentiableAt ℝ u w := fun w => hu.contDiffAt.differentiableAt (by simp)
  have hdf : ∀ k w, DifferentiableAt ℝ (f k) w := fun k w => (hf k).contDiffAt.differentiableAt (by simp)
  set r : ℕ → ℝ := fun k => (1 + ‖z k‖) / 4 with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  -- the affine reparametrisation
  set m : ℕ → ℂ → ℂ := fun k ζ => z k + (r k : ℂ) * ζ with hm
  have hmd : ∀ k ζ, HasDerivAt (m k) (r k : ℂ) ζ := fun k ζ => by
    have h := ((hasDerivAt_id ζ).const_mul (r k : ℂ)).const_add (z k)
    rw [mul_one] at h; exact h
  have hm0 : ∀ k, m k 0 = z k := fun k => by simp [hm]
  have hmC : ∀ k, ContDiff ℝ ∞ (m k) := fun k => contDiff_const.add (contDiff_const.mul contDiff_id)
  have hmf : ∀ k ζ, HasFDerivAt (m k) (r k • ContinuousLinearMap.id ℝ ℂ) ζ := fun k ζ => by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul (r k)).const_add (z k)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [hm]
  have hmn : ∀ k, ∀ ζ ∈ ball (0 : ℂ) 1, 1 + ‖z k‖ ≤ 2 * (1 + ‖m k ζ‖) := by
    intro k ζ hζ
    have h1 : ‖(r k : ℂ) * ζ‖ ≤ r k := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le]
      exact mul_le_of_le_one_right (hr0 k).le (mem_ball_zero_iff.1 hζ).le
    have h2 : ‖z k‖ ≤ ‖m k ζ‖ + ‖(r k : ℂ) * ζ‖ := by
      have := norm_sub_le (m k ζ) ((r k : ℂ) * ζ)
      simpa [hm] using this
    have : r k = (1 + ‖z k‖) / 4 := rfl
    linarith [norm_nonneg (z k)]
  set b : ℕ → ℝ := fun k => -aCoord H (u (z k)) with hb
  set v : ℕ → ℂ → V 1 := fun k ζ => Real.exp (2 * b k) • u (m k ζ) with hv
  set g : ℕ → ℂ → V 1 := fun k ζ => Real.exp (2 * b k) • f k (m k ζ) with hg
  have hc0 : ∀ k, 0 < Real.exp (2 * b k) := fun k => Real.exp_pos _
  have hvC : ∀ k, ContDiff ℝ ∞ (v k) := fun k => (hu.comp (hmC k)).const_smul _
  have hgC : ∀ k, ContDiff ℝ ∞ (g k) := fun k => ((hf k).comp (hmC k)).const_smul _
  have hv0 : ∀ k ζ, v k ζ ≠ 0 := fun k ζ => smul_ne_zero (hc0 k).ne' (hu0 _)
  -- rescaled maps are holomorphic
  have hol : ∀ (J' : V 1 → V 1 →L[ℝ] V 1) (h : ℂ → V 1), JHolomorphic.IsJHolomorphicOn (Jtilde H J') Set.univ h →
      ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J') Set.univ (fun ζ => Real.exp (2 * b k) • h (m k ζ)) := by
    intro J' h hh k ζ _
    obtain ⟨h1, h2⟩ := hh (m k ζ) (Set.mem_univ _)
    have hd : HasFDerivAt (fun ζ => Real.exp (2 * b k) • h (m k ζ))
        (Real.exp (2 * b k) • ((fderiv ℝ h (m k ζ)).comp (r k • ContinuousLinearMap.id ℝ ℂ))) ζ :=
      by
      have h3 := (h1.hasFDerivAt).comp ζ (hmf k ζ)
      exact h3.const_smul (Real.exp (2 * b k))
    refine ⟨hd.differentiableAt, ?_⟩
    unfold JHolomorphic.dbarJ at h2 ⊢
    rw [hd.fderiv, jtilde_smul_of_pos H hH J' _ (hc0 k)]
    have : ∀ x : ℂ, (Real.exp (2 * b k) • ((fderiv ℝ h (m k ζ)).comp (r k • ContinuousLinearMap.id ℝ ℂ))) x =
        (Real.exp (2 * b k) * r k) • fderiv ℝ h (m k ζ) x := by
      intro x
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_smul]
    rw [this, this, map_smul, ← smul_add, h2, smul_zero]
  have hvJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ (v k) := fun k => hol J u huJ k
  have hgJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H (Js k)) Set.univ (g k) := fun k => hol (Js k) (f k) (hfJ k) k
  -- gradient bound
  have haud : ∀ w, DifferentiableAt ℝ (fun y => aCoord H (u y)) w := fun w =>
    ((hAd _ (hu0 w)).differentiableAt (by simp)).comp w (hdu w)
  have hpud : ∀ w, DifferentiableAt ℝ (fun y => proj H (u y)) w := fun w =>
    ((hPd _ (hu0 w)).differentiableAt (by simp)).comp w (hdu w)
  have hgn0 : ∀ w, 0 ≤ gradNorm H u w := fun w => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (hgn0 0)).trans (hC 0)
  have hgrad : ∀ k, ∀ ζ ∈ ball (0 : ℂ) 1, r k * gradNorm H u (m k ζ) ≤ C := by
    intro k ζ hζ
    have h1 := hmn k ζ hζ
    have h2 := hC (m k ζ)
    have : r k ≤ 1 + ‖m k ζ‖ := by
      have : r k = (1 + ‖z k‖) / 4 := rfl
      linarith [norm_nonneg (m k ζ)]
    exact (mul_le_mul_of_nonneg_right this (hgn0 _)).trans h2
  have hav : ∀ k ζ, aCoord H (v k ζ) = b k + aCoord H (u (m k ζ)) := fun k ζ => (scale H hH J hJ (hu0 _) _).2
  have hpv : ∀ k ζ, proj H (v k ζ) = proj H (u (m k ζ)) := fun k ζ => (scale H hH J hJ (hu0 _) _).1
  have hag : ∀ k ζ, aCoord H (g k ζ) = b k + aCoord H (f k (m k ζ)) := fun k ζ => (scale H hH J hJ (hf0 _ _) _).2
  have hpg : ∀ k ζ, proj H (g k ζ) = proj H (f k (m k ζ)) := fun k ζ => (scale H hH J hJ (hf0 _ _) _).1
  have hgnv : ∀ k ζ, gradNorm H (v k) ζ = r k * gradNorm H u (m k ζ) := by
    intro k ζ
    have h1 := gradNorm_comp_of_differentiableAt H u (m k) ζ (hmd k ζ).differentiableAt (haud _) (hpud _)
    rw [(hmd k ζ).deriv, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le] at h1
    rw [← h1]
    unfold gradNorm
    have e1 : (fun y => aCoord H (v k y)) = fun y => b k + aCoord H (u (m k y)) := funext (hav k)
    have e2 : (fun y => proj H (v k y)) = fun y => proj H (u (m k y)) := funext (hpv k)
    rw [e1, e2, fderiv_const_add]
  have habd : ∀ k, ∀ ζ ∈ ball (0 : ℂ) 1, |aCoord H (v k ζ)| ≤ C := by
    intro k ζ hζ
    have h1 : aCoord H (v k 0) = 0 := by rw [hav, hm0]; simp [hb]
    have h2 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun y => aCoord H (v k y)) (C := C)
      (fun x _ => ((hAd _ (hv0 k x)).differentiableAt (by simp)).comp x ((hvC k).contDiffAt.differentiableAt (by simp)))
      (fun x hx => by
        have := hgrad k x hx
        rw [← hgnv] at this
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans this)
      (mem_ball_self one_pos) hζ
    simp only [h1, sub_zero, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_of_le_one_right hC0 (mem_ball_zero_iff.1 hζ).le)
  obtain ⟨M, hM⟩ := norm_fderiv_le_mul_gradNorm H hH J hJ C
  have hS := isCompact_energySurface H hH
  -- compactness
  have hsub := exists_subseq_tendstoCInftyLocOn_of_isOpen (Jtilde H J) {y | y ≠ 0}
    (jtilde_isAlmostComplexOn H hH J hJ).1 (ball (0 : ℂ) 1) isOpen_ball v (fun k => (hvC k).contDiffOn)
    (fun k ζ _ => hvJ k ζ (Set.mem_univ _)) (fun K hK _ => by
      refine ⟨(fun q : ℝ × V 1 => Real.exp (2 * q.1) • q.2) '' (Set.Icc (-C) C ×ˢ energySurface H),
        (isCompact_Icc.prod hS).image (by fun_prop), ?_, |M| * C, ?_⟩
      · rintro _ ⟨⟨a, x⟩, ⟨-, hx⟩, rfl⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          have := hH.2.2 0 hx
          simp at this
        exact smul_ne_zero (Real.exp_pos _).ne' hx0
      · intro k ζ hζ
        obtain ⟨h1, h2⟩ := eq_exp H hH J hJ (hv0 k ζ)
        refine ⟨⟨(aCoord H (v k ζ), proj H (v k ζ)), ⟨abs_le.1 (habd k ζ (hK hζ)), h1⟩, h2.symm⟩, ?_⟩
        refine (hM (v k) ζ ((hvC k).contDiffAt.differentiableAt (by simp)) (hv0 k ζ) (habd k ζ (hK hζ))).trans ?_
        have h3 := hgrad k ζ (hK hζ)
        rw [← hgnv] at h3
        have h4 : 0 ≤ gradNorm H (v k) ζ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        exact mul_le_mul (le_abs_self M) h3 h4 (abs_nonneg _))
  obtain ⟨φ, hφ, w, hwC, hwJ, hwO, hvw⟩ := hsub
  have hvlu : TendstoLocallyUniformlyOn (fun j => v (φ j)) w atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hKc
    have := hvw K hK hKc 0
    rw [Metric.tendstoUniformlyOn_iff] at this ⊢
    intro ε hε
    filter_upwards [this ε hε] with j hj x hx
    have h := hj x hx
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at h
    simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using h
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have hglu : TendstoLocallyUniformlyOn (fun j => g (φ j)) w atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hvlu ⊢
    intro K hK hKc
    have h1 := hvlu K hK hKc
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    have h2 : Tendsto (fun j => Real.exp (2 * C) * (Real.exp 2 + 2 * Real.exp 2 * R) * e (φ j)) atTop (𝓝 0) := by
      simpa using (he.comp hφ.tendsto_atTop).const_mul (Real.exp (2 * C) * (Real.exp 2 + 2 * Real.exp 2 * R))
    filter_upwards [h1 (ε / 2) (half_pos hε), h2.eventually (gt_mem_nhds (half_pos hε))] with j hj hj2 x hx
    have h3 : ‖g (φ j) x - v (φ j) x‖ ≤ Real.exp (2 * C) * (Real.exp 2 + 2 * Real.exp 2 * R) * e (φ j) := by
      rw [(eq_exp H hH J hJ (hv0 (φ j) x)).2,
        (eq_exp H hH J hJ (show g (φ j) x ≠ 0 from smul_ne_zero (hc0 _).ne' (hf0 _ _))).2]
      refine dist_le (habd _ x (hK hx)) ?_ (he1 _) ?_ (hR _ (eq_exp H hH J hJ (hv0 (φ j) x)).1)
      · rw [hav, hag, add_sub_add_left_eq_sub]; exact ha _ _
      · rw [hpv, hpg]; exact hp _ _
    calc dist (w x) (g (φ j) x) ≤ dist (w x) (v (φ j) x) + dist (v (φ j) x) (g (φ j) x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hj x hx) (by
          rw [dist_comm, dist_eq_norm]; exact h3.trans hj2.le)
      _ = ε := add_halves ε
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hAC := (jtilde_isAlmostComplexOn H hH J hJ).1
  have hvD := (JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn (Jtilde H J)
    (fun _ => Jtilde H J) {y | y ≠ 0} hAC (fun _ => hAC)
    (fun K _ _ m => fun s hs => Eventually.of_forall fun _ x _ => refl_mem_uniformity hs) (ball 0 1) isOpen_ball (fun j => v (φ j))
    (fun j => ((hvC _).of_le (by simp)).contDiffOn) (fun j ζ _ => hvJ _ ζ (Set.mem_univ _)) w hwC.continuousOn hwO
    hvlu).2.2
  have hgD := (JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn (Jtilde H J)
    (fun j => Jtilde H (Js (φ j))) {y | y ≠ 0} hAC (fun j => (jtilde_isAlmostComplexOn H hH _ (hJs _)).1)
    (fun K hK hKc m => fun s hs => hφ.tendsto_atTop.eventually (hconv K hK hKc m s hs)) (ball 0 1) isOpen_ball
    (fun j => g (φ j))
    (fun j => ((hgC _).of_le (by simp)).contDiffOn) (fun j ζ _ => hgJ _ ζ (Set.mem_univ _)) w hwC.continuousOn hwO
    hglu).2.2
  have hw0 : w 0 ≠ 0 := hwO h0
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : V 1 → F)
      (_ : ∀ y : V 1, y ≠ 0 → ContDiffAt ℝ ∞ G y),
      Tendsto (fun j => ‖fderiv ℝ (fun y => G (g (φ j) y)) 0 - fderiv ℝ (fun y => G (v (φ j) y)) 0‖) atTop (𝓝 0) := by
    intro F _ _ G hG
    have h1 := comp_lim G hG (fun j => g (φ j)) w 0 (fun j => (hgC _).contDiffAt.differentiableAt (by simp)) hw0
      (hglu.tendsto_at h0) (hgD.tendsto_at h0)
    have h2 := comp_lim G hG (fun j => v (φ j)) w 0 (fun j => (hvC _).contDiffAt.differentiableAt (by simp)) hw0
      (hvlu.tendsto_at h0) (hvD.tendsto_at h0)
    simpa using (h1.sub h2).norm
  have hresc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℂ → F) (k : ℕ),
      DifferentiableAt ℝ h (z k) → fderiv ℝ (fun y => h (m k y)) 0 = r k • fderiv ℝ h (z k) := by
    intro F _ _ h k hh
    have h1 : HasFDerivAt (fun y => h (m k y)) ((fderiv ℝ h (z k)).comp (r k • ContinuousLinearMap.id ℝ ℂ)) 0 := by
      have h2 : HasFDerivAt h (fderiv ℝ h (z k)) (m k 0) := by rw [hm0]; exact hh.hasFDerivAt
      exact h2.comp 0 (hmf k 0)
    rw [h1.fderiv]; ext x; simp
  refine ⟨φ, hφ, ?_⟩
  have h1 := ((key _ hAd).add (key _ hPd)).const_mul 4
  simp only [add_zero, mul_zero] at h1
  refine h1.congr fun j => ?_
  have hafd : DifferentiableAt ℝ (fun y => aCoord H (f (φ j) y)) (z (φ j)) :=
    ((hAd _ (hf0 _ _)).differentiableAt (by simp)).comp _ (hdf _ _)
  have hpfd : DifferentiableAt ℝ (fun y => proj H (f (φ j) y)) (z (φ j)) :=
    ((hPd _ (hf0 _ _)).differentiableAt (by simp)).comp _ (hdf _ _)
  have e1 : (fun y => aCoord H (v (φ j) y)) = fun y => b (φ j) + aCoord H (u (m (φ j) y)) := funext (hav _)
  have e2 : (fun y => proj H (v (φ j) y)) = fun y => proj H (u (m (φ j) y)) := funext (hpv _)
  have e3 : (fun y => aCoord H (g (φ j) y)) = fun y => b (φ j) + aCoord H (f (φ j) (m (φ j) y)) := funext (hag _)
  have e4 : (fun y => proj H (g (φ j) y)) = fun y => proj H (f (φ j) (m (φ j) y)) := funext (hpg _)
  rw [e1, e2, e3, e4, fderiv_const_add, fderiv_const_add, hresc (fun y => aCoord H (u y)) _ (haud _),
    hresc (fun y => proj H (u y)) _ (hpud _), hresc (fun y => aCoord H (f (φ j) y)) _ hafd,
    hresc (fun y => proj H (f (φ j) y)) _ hpfd, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg (hr0 _).le]
  have : r (φ j) = (1 + ‖z (φ j)‖) / 4 := rfl
  rw [this]; ring

private theorem main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure H (Js k))
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (Js k)) (Jtilde H J) {y | y ≠ 0})
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (huJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u)
    (C : ℝ) (hC : ∀ z, (1 + ‖z‖) * gradNorm H u z ≤ C)
    (f : ℕ → ℂ → V 1) (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf0 : ∀ k z, f k z ≠ 0)
    (hfJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H (Js k)) Set.univ (f k))
    (hclose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |aCoord H (f k z) - aCoord H (u z)| ≤ ε ∧
      ‖proj H (f k z) - proj H (u z)‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ k in atTop, IsCylCloseTo H ε (f k) u := by
  intro ε hε
  by_contra hcon
  -- bad indices, chosen with closeness `1/(n+1)`
  have hfr : ∃ᶠ k in atTop, ¬ ∀ z : ℂ, (1 + ‖z‖) *
      (‖fderiv ℝ (fun w => aCoord H (f k w)) z - fderiv ℝ (fun w => aCoord H (u w)) z‖ +
      ‖fderiv ℝ (fun w => proj H (f k w)) z - fderiv ℝ (fun w => proj H (u w)) z‖) ≤ ε := by
    intro h
    apply hcon
    filter_upwards [h, hclose ε hε] with k h1 h2 z
    exact ⟨(h2 z).1, (h2 z).2, not_not.1 h1 z⟩
  have hex : ∀ n : ℕ, ∃ k, n ≤ k ∧ (∀ z, |aCoord H (f k z) - aCoord H (u z)| ≤ 1 / ((n : ℝ) + 1) ∧
      ‖proj H (f k z) - proj H (u z)‖ ≤ 1 / ((n : ℝ) + 1)) ∧ ∃ z : ℂ, ε < (1 + ‖z‖) *
      (‖fderiv ℝ (fun w => aCoord H (f k w)) z - fderiv ℝ (fun w => aCoord H (u w)) z‖ +
      ‖fderiv ℝ (fun w => proj H (f k w)) z - fderiv ℝ (fun w => proj H (u w)) z‖) := by
    intro n
    obtain ⟨k, h1, h2, h3⟩ := (hfr.and_eventually
      ((hclose (1 / ((n : ℝ) + 1)) (by positivity)).and (eventually_ge_atTop n))).exists
    push_neg at h1
    exact ⟨k, h3, h2, h1⟩
  choose κ hκ hκc z hz using hex
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  obtain ⟨φ, hφ, hlim⟩ := core H hH J hJ (fun n => Js (κ n)) (fun n => hJs _)
    (fun K hK hKc m => fun s hs => hκt.eventually (hconv K hK hKc m s hs)) u hu hu0 huJ C hC
    (fun n => f (κ n)) (fun n => hf _) (fun n => hf0 _) (fun n => hfJ _) (fun n => 1 / ((n : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]) (fun n z => (hκc n z).1) (fun n z => (hκc n z).2) z
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact absurd (hz (φ j)) (not_lt.2 hj.le)

end CJC

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure H (Js k))
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (Js k)) (Jtilde H J) {y | y ≠ 0})
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (huJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u)
    (C : ℝ) (hC : ∀ z, (1 + ‖z‖) * gradNorm H u z ≤ C)
    (f : ℕ → ℂ → V 1) (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf0 : ∀ k z, f k z ≠ 0)
    (hfJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H (Js k)) Set.univ (f k))
    (hclose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |aCoord H (f k z) - aCoord H (u z)| ≤ ε ∧
      ‖proj H (f k z) - proj H (u z)‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ k in atTop, IsCylCloseTo H ε (f k) u :=
  CJC.main H hH J hJ Js hJs hconv u hu hu0 huJ C hC f hf hf0 hfJ hclose

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Uniform `C⁰` closeness of pseudoholomorphic planes implies uniform `C¹` closeness in cylindrical scale. Let
`J`, `Js k` be compatible structures with `J̃_{Js k} → J̃_J` in `C^∞_loc(V 1 \ {0})`. Let `u : ℂ → V 1 \ {0}` be a
`J̃`-holomorphic plane with `(1 + ‖z‖) |∇u(z)| ≤ C`, and let `f k : ℂ → V 1 \ {0}` be holomorphic for `J̃_{Js k}`. If
`aCoord H (f k z) - aCoord H (u z)` and `proj H (f k z) - proj H (u z)` tend to `0` uniformly in `z ∈ ℂ`, then for every
`ε > 0` the plane `f k` is `ε`-close to `u` in the sense of `IsCylCloseTo` for all large `k`. -/
theorem eventually_isCylCloseTo_of_forall_aCoord_proj_sub_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure H (Js k))
    (hconv : JHolomorphic.TendstoCInftyLocOn (fun k => Jtilde H (Js k)) (Jtilde H J) {y | y ≠ 0})
    (u : ℂ → V 1) (hu : ContDiff ℝ ∞ u) (hu0 : ∀ z, u z ≠ 0)
    (huJ : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Set.univ u)
    (C : ℝ) (hC : ∀ z, (1 + ‖z‖) * gradNorm H u z ≤ C)
    (f : ℕ → ℂ → V 1) (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf0 : ∀ k z, f k z ≠ 0)
    (hfJ : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H (Js k)) Set.univ (f k))
    (hclose : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |aCoord H (f k z) - aCoord H (u z)| ≤ ε ∧
      ‖proj H (f k z) - proj H (u z)‖ ≤ ε) :
    ∀ ε > 0, ∀ᶠ k in atTop, IsCylCloseTo H ε (f k) u := by
  first
  | exact _root_.solution H hH J hJ Js hJs hconv u hu hu0 huJ C hC f hf hf0 hfJ hclose
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
