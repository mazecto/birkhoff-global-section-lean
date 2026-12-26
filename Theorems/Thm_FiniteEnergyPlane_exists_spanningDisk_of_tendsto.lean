import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_tendsto_scaleToS_of_tendsto

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem nbl_ne_zero {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : x ≠ 0 := by
  intro h0
  have := hH.2.2 x hx
  rw [h0, map_zero] at this
  exact lt_irrefl _ this

private theorem nbl_scale {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private theorem nbl_smooth {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => Real.exp (-2 * aCoord H z)) y :=
    (contDiffAt_const.mul (contDiffAt_aCoord_proj H hH y hy).1).exp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  rw [aCoord, show -2 * (-Real.log (scaleToS H z) / 2) = Real.log (scaleToS H z) by ring,
    Real.exp_log (nbl_scale H hH z hz).1]

private theorem nbl_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {F : ι → E →L[ℝ] ℝ} {v : ι → E} {F₀ : E →L[ℝ] ℝ} {v₀ : E} (hF : Tendsto F l (𝓝 F₀))
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun p => F p (v p)) l (𝓝 (F₀ v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.tendsto (F₀, v₀)).comp
    (hF.prodMk_nhds hv)

private theorem nbl_omega (u v : V 1) :
    omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem nbl_omega_cont : Continuous fun q : V 1 × V 1 => omega0 q.1 q.2 := by
  simp only [nbl_omega]
  fun_prop

private theorem nbl_omega_tendsto {ι : Type*} {l : Filter ι} {u v : ι → V 1} {u₀ v₀ : V 1}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun p => omega0 (u p) (v p)) l (𝓝 (omega0 u₀ v₀)) := by
  have a := tendsto_pi_nhds.1 hu
  have b := tendsto_pi_nhds.1 hv
  simp only [nbl_omega]
  exact ((((a 0).mul (b 1)).sub ((a 1).mul (b 0))).add ((a 2).mul (b 3))).sub ((a 3).mul (b 2))

private theorem nbl_liouville (x v : V 1) (f d : ℝ) :
    liouville (f • x) (f • v + d • x) = f ^ 2 * liouville x v := by
  simp only [liouville, nbl_omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The rescaled disk has the same characteristic field up to the factor `f ^ 2`. -/
private theorem nbl_charField (e e' : ℂ → V 1) (f : ℂ → ℝ) (z : ℂ) (hv : e' z = f z • e z)
    (hd : ∀ w, ∃ d : ℝ, fderiv ℝ e' z w = f z • fderiv ℝ e z w + d • e z) :
    charField e' z = (f z ^ 2) • charField e z := by
  obtain ⟨a, ha⟩ := hd 1
  obtain ⟨b, hb⟩ := hd Complex.I
  unfold charField ds dt
  rw [ha, hb, hv, nbl_liouville, nbl_liouville]
  refine Complex.ext ?_ ?_
  · rw [Complex.smul_re, smul_eq_mul]
  rw [Complex.smul_im, smul_eq_mul]
  change -(f z ^ 2 * _) = f z ^ 2 * -_
  ring

private theorem nbl_area_lt_top (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) : diskArea e < ⊤ := by
  have hc : Continuous (fderiv ℝ e) := he.continuous_fderiv (by simp)
  have hw : Continuous (fun z => omega0 (ds e z) (dt e z)) :=
    nbl_omega_cont.comp ((hc.clm_apply continuous_const).prodMk (hc.clm_apply continuous_const))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hw.continuousOn
  calc diskArea e ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal M :=
        setLIntegral_mono measurable_const fun z hz =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z (ball_subset_closedBall hz)))
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- Areas are upper semicontinuous under joint convergence of the area densities. -/
private theorem nbl_area (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (e' : ℕ → ℂ → V 1)
    (hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto
      (fun p : ℕ × ℂ => omega0 (ds (e' p.1) p.2) (dt (e' p.1) p.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (omega0 (ds e z) (dt e z)))) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ k in atTop, diskArea (e' k) < diskArea e + ENNReal.ofReal η := by
  have hc : Continuous (fderiv ℝ e) := he.continuous_fderiv (by simp)
  have hw : Continuous (fun z => omega0 (ds e z) (dt e z)) :=
    nbl_omega_cont.comp ((hc.clm_apply continuous_const).prodMk (hc.clm_apply continuous_const))
  set ε : ℝ := η / 8 with hε
  have hε0 : 0 < ε := by positivity
  have hmem : {p : ℕ × ℂ | omega0 (ds (e' p.1) p.2) (dt (e' p.1) p.2) <
      omega0 (ds e p.2) (dt e p.2) + ε} ∈ (atTop : Filter ℕ) ×ˢ 𝓝ˢ (closedBall (0 : ℂ) 1) := by
    refine (isCompact_closedBall (0 : ℂ) 1).mem_prod_nhdsSet_of_forall fun z hz => ?_
    have h2 : Tendsto (fun p : ℕ × ℂ => omega0 (ds e p.2) (dt e p.2) + ε) (atTop ×ˢ 𝓝 z)
        (𝓝 (omega0 (ds e z) (dt e z) + ε)) :=
      ((hw.tendsto z).comp tendsto_snd).add_const ε
    exact (hlim z hz).eventually_lt h2 (by linarith)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hmem
  filter_upwards [hA] with k hk
  have hvol : volume (ball (0 : ℂ) 1) = ENNReal.ofReal π := by
    rw [Complex.volume_ball]
    simp [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
    rfl
  have h1 : diskArea (e' k) ≤ diskArea e + ENNReal.ofReal (ε * π) := by
    calc diskArea (e' k) ≤ ∫⁻ z in ball (0 : ℂ) 1,
          (ENNReal.ofReal (omega0 (ds e z) (dt e z)) + ENNReal.ofReal ε) := by
          refine setLIntegral_mono (by
            exact (ENNReal.measurable_ofReal.comp hw.measurable).add_const _) fun z hz => ?_
          have h := hAB (Set.mk_mem_prod hk (subset_of_mem_nhdsSet hB (ball_subset_closedBall hz)))
          exact (ENNReal.ofReal_le_ofReal (le_of_lt h)).trans ENNReal.ofReal_add_le
      _ = diskArea e + ENNReal.ofReal (ε * π) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol,
            ← ENNReal.ofReal_mul hε0.le]
          rfl
  refine h1.trans_lt ?_
  refine ENNReal.add_lt_add_left (nbl_area_lt_top e he).ne ?_
  refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ?_
  have := Real.pi_lt_four
  rw [hε]; nlinarith

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem nbl_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set (V 1), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (C : Set (V 1)) (hC : ∀ k, ∀ y ∈ C, Hs k y = 1) (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H C e ρ)
    (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ e' : ℕ → ℂ → V 1,
      (∀ k, IsSpanningDisk (Hs k) C (e' k) r ∧ HasNicelyEllipticPoint (e' k) z₀ r) ∧
      ∀ᶠ k in atTop, diskArea (e' k) < diskArea e + ENNReal.ofReal η := by
  obtain ⟨⟨hes, hρ, heS, hei, hed⟩, heC, heb⟩ := he
  obtain ⟨hz1, hzero, a, b, ha, hb, htr, hdet⟩ := hz₀
  have hne : ∀ z ∈ ball (0 : ℂ) ρ, e z ≠ 0 := fun z hz => nbl_ne_zero H hH _ (heS hz)
  have hrb : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  have hsph : sphere (0 : ℂ) 1 ⊆ ball 0 r := fun z hz => by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz]; exact hr
  have hdisk : closedBall (0 : ℂ) 1 ⊆ ball 0 r := closedBall_subset_ball hr
  let χ : ContDiffBump (0 : ℂ) := ⟨r, (r + ρ) / 2, by linarith, by linarith⟩
  let f : ℕ → ℂ → ℝ := fun k z => scaleToS (Hs k) (e z)
  let e' : ℕ → ℂ → V 1 := fun k z => χ z • (f k z • e z)
  have hfs : ∀ k, ∀ z ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ (f k) z := fun k z hz =>
    (nbl_smooth _ (hHs k) _ (hne z hz)).comp z hes.contDiffAt
  have hf0 : ∀ k, ∀ z ∈ ball (0 : ℂ) ρ, 0 < f k z := fun k z hz =>
    (nbl_scale _ (hHs k) _ (hne z hz)).1
  have heq : ∀ k, ∀ z ∈ ball (0 : ℂ) r, e' k z = f k z • e z := fun k z hz => by
    simp only [e']
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  have hed1 : ∀ z, HasFDerivAt e (fderiv ℝ e z) z := fun z =>
    (hes.differentiable (by simp) z).hasFDerivAt
  have hfd : ∀ k, ∀ z ∈ ball (0 : ℂ) ρ, HasFDerivAt (f k)
      ((fderiv ℝ (scaleToS (Hs k)) (e z)).comp (fderiv ℝ e z)) z := fun k z hz =>
    (((nbl_smooth _ (hHs k) _ (hne z hz)).differentiableAt (by simp)).hasFDerivAt).comp z (hed1 z)
  have hd : ∀ k, ∀ z ∈ ball (0 : ℂ) r, ∀ w, fderiv ℝ (e' k) z w = f k z • fderiv ℝ e z w +
      (fderiv ℝ (scaleToS (Hs k)) (e z) (fderiv ℝ e z w)) • e z := by
    intro k z hz w
    have hev : e' k =ᶠ[𝓝 z] fun y => f k y • e y := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using heq k y hy
    have h1 : HasFDerivAt (fun y => f k y • e y) _ z := (hfd k z (hrb hz)).smul (hed1 z)
    rw [hev.fderiv_eq, h1.fderiv]
    rfl
  -- `dH` kills the tangent vectors of the disk
  have hdH : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have h1 := ((hH.1.differentiable (by simp) (e z)).hasFDerivAt).comp z (hed1 z)
    have h2 : H ∘ e =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using heS hy
    have h3 := h1.unique ((hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq h2)
    simpa using DFunLike.congr_fun h3 w
  have hf1 : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, f k z = 1 := by
    intro k z hz
    have h1 : Hs k (e z) = 1 := hC k _ (heC ▸ Set.mem_image_of_mem e hz)
    have h2 := hne z (hrb (hsph hz))
    exact ((hHs k).2.1 _ h2).unique (nbl_scale _ (hHs k) _ h2) ⟨one_pos, by rwa [one_smul]⟩
  have hchar : ∀ k, ∀ z ∈ ball (0 : ℂ) r, charField (e' k) z = (f k z ^ 2) • charField e z :=
    fun k z hz => nbl_charField e (e' k) (f k) z (heq k z hz) fun w => ⟨_, hd k z hz w⟩
  refine ⟨e', fun k => ⟨⟨⟨?_, hr, ?_, ?_, ?_⟩, ?_, ?_⟩, hz1, ?_, ?_⟩, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < ρ
    · have hz' : z ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 hz
      exact χ.contDiff.contDiffAt.smul ((hfs k z hz').smul hes.contDiffAt)
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        simp only [mem_closedBall, dist_zero_right, not_le]
        change (r + ρ) / 2 < ‖z‖
        linarith [not_lt.1 hz]
      have h0 : e' k =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
        simp only [e']; rw [hw]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro z hz
    rw [heq k z hz]
    exact (nbl_scale _ (hHs k) _ (hne z (hrb hz))).2
  · intro z hz w hw hzw
    rw [heq k z hz, heq k w hw] at hzw
    have h1 := hf0 k z (hrb hz)
    have h2 := hf0 k w (hrb hw)
    have h3 : e w = ((f k w)⁻¹ * f k z) • e z := by
      rw [mul_smul, hzw, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
    have h4 : (f k w)⁻¹ * f k z = 1 :=
      (hH.2.1 _ (hne z (hrb hz))).unique ⟨by positivity, by rw [← h3]; exact heS (hrb hw)⟩
        ⟨one_pos, by rw [one_smul]; exact heS (hrb hz)⟩
    rw [h4, one_smul] at h3
    exact hei (hrb hz) (hrb hw) h3.symm
  · intro z hz
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hd k z hz] at hw
    have h1 := congrArg (fderiv ℝ H (e z)) hw
    rw [map_add, map_smul, map_smul, hdH z (hrb hz), smul_zero, zero_add, map_zero,
      smul_eq_mul] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (hH.2.2 _ (heS (hrb hz))).ne'
    rw [h2, zero_smul, add_zero] at hw
    have h3 := (smul_eq_zero.1 hw).resolve_left (hf0 k z (hrb hz)).ne'
    exact hed z (hrb hz) (h3.trans (map_zero _).symm)
  · rw [← heC]
    refine Set.image_congr fun z hz => ?_
    rw [heq k z (hsph hz), hf1 k z hz, one_smul]
  · intro z hz
    rw [hd k z (hsph hz), heq k z (hsph hz), nbl_liouville, hf1 k z hz]
    simpa using heb z hz
  · intro z hz
    rw [hchar k z hz, smul_eq_zero, ← hzero z (hrb hz)]
    exact or_iff_right (pow_pos (hf0 k z (hrb hz)) 2).ne'
  · have hz0r : z₀ ∈ ball (0 : ℂ) r := hdisk (ball_subset_closedBall hz1)
    set c := f k z₀ ^ 2 with hc
    have hc0 : 0 < c := pow_pos (hf0 k z₀ (hrb hz0r)) 2
    have hdiff : DifferentiableAt ℝ (charField e) z₀ := by
      by_contra h
      rw [fderiv_zero_of_not_differentiableAt h] at htr
      simp at htr
      linarith
    have hev : charField (e' k) =ᶠ[𝓝 z₀] fun z => (f k z ^ 2) • charField e z := by
      filter_upwards [isOpen_ball.mem_nhds hz0r] with y hy using hchar k y hy
    have hfz : charField e z₀ = 0 := (hzero z₀ (hrb hz0r)).2 rfl
    have hD : fderiv ℝ (charField (e' k)) z₀ = c • fderiv ℝ (charField e) z₀ := by
      have h1 : DifferentiableAt ℝ (fun z => f k z ^ 2) z₀ :=
        (((hfs k z₀ (hrb hz0r)).differentiableAt (by simp))).pow 2
      have h2 : HasFDerivAt (fun z => (f k z ^ 2) • charField e z) (c • fderiv ℝ (charField e) z₀ +
          (fderiv ℝ (fun z => f k z ^ 2) z₀).smulRight (charField e z₀)) z₀ :=
        h1.hasFDerivAt.smul hdiff.hasFDerivAt
      rw [hev.fderiv_eq, h2.fderiv, hfz, ContinuousLinearMap.smulRight_zero, add_zero]
    refine ⟨c * a, c * b, by positivity, by positivity, ?_, ?_⟩
    · rw [hD, ContinuousLinearMap.coe_smul, map_smul, htr, smul_eq_mul]; ring
    · rw [hD, ContinuousLinearMap.coe_smul, LinearMap.det_smul, hdet, Complex.finrank_real_complex]
      ring
  · refine nbl_area e hes e' (fun z hz => ?_) η hη
    have hzr := hdisk hz
    have hfst : Tendsto (Prod.fst : ℕ × ℂ → ℕ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
    have hsnd : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hmap : Tendsto (fun p : ℕ × ℂ => (p.1, e p.2)) (atTop ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (e z)) :=
      hfst.prodMk ((hes.continuous.tendsto z).comp hsnd)
    obtain ⟨hA, hB⟩ := tendsto_scaleToS_of_tendsto H hH Hs hHs (fun m _ => hconv m) (e z)
      (heS (hrb hzr))
    have hA' := hA.comp hmap
    have hB' := hB.comp hmap
    have hE : Tendsto (fun p : ℕ × ℂ => e p.2) (atTop ×ˢ 𝓝 z) (𝓝 (e z)) :=
      (hes.continuous.tendsto z).comp hsnd
    have hw : ∀ w : ℂ, Tendsto (fun p : ℕ × ℂ => fderiv ℝ (e' p.1) p.2 w) (atTop ×ˢ 𝓝 z)
        (𝓝 (fderiv ℝ e z w)) := by
      intro w
      have hDe : Tendsto (fun p : ℕ × ℂ => fderiv ℝ e p.2 w) (atTop ×ˢ 𝓝 z)
          (𝓝 (fderiv ℝ e z w)) :=
        (((hes.continuous_fderiv (by simp)).clm_apply continuous_const).tendsto z).comp hsnd
      have h1 := nbl_apply hB' hDe
      have h2 := (hA'.smul hDe).add (h1.smul hE)
      have h3 : (1 : ℝ) • fderiv ℝ e z w +
          ((-(fderiv ℝ H (e z) (e z))⁻¹ • fderiv ℝ H (e z)) (fderiv ℝ e z w)) • e z =
          fderiv ℝ e z w := by
        rw [ContinuousLinearMap.smul_apply, hdH z (hrb hzr)]; simp
      rw [h3] at h2
      have hev : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, p.2 ∈ ball (0 : ℂ) r :=
        hsnd.eventually (isOpen_ball.mem_nhds hzr)
      exact h2.congr' (hev.mono fun p hp => (hd p.1 p.2 hp w).symm)
    exact nbl_omega_tendsto (hw 1) (hw Complex.I)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set (V 1), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (C : Set (V 1)) (hC : ∀ k, ∀ y ∈ C, Hs k y = 1) (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H C e ρ)
    (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ e' : ℕ → ℂ → V 1,
      (∀ k, IsSpanningDisk (Hs k) C (e' k) r ∧ HasNicelyEllipticPoint (e' k) z₀ r) ∧
      ∀ᶠ k in atTop, diskArea (e' k) < diskArea e + ENNReal.ofReal η :=
  nbl_main H hH Hs hHs hconv C hC e ρ he z₀ hz₀ r hr hrρ η hη

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), § 3.1 (nearby levels). Let `Hs k → H` in `C^∞_loc`, all levels strictly star-shaped, and let `C` be a set
in all the levels. A spanning disk of `C` in `S` whose characteristic field has exactly one zero, positive and nicely elliptic, gives
such spanning disks of `C` in the levels of `Hs k`, with area at most that of the given disk plus any `η > 0` for large `k`. -/
theorem exists_spanningDisk_of_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set (V 1), IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (C : Set (V 1)) (hC : ∀ k, ∀ y ∈ C, Hs k y = 1) (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H C e ρ)
    (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ e' : ℕ → ℂ → V 1,
      (∀ k, IsSpanningDisk (Hs k) C (e' k) r ∧ HasNicelyEllipticPoint (e' k) z₀ r) ∧
      ∀ᶠ k in atTop, diskArea (e' k) < diskArea e + ENNReal.ofReal η := by
  first
  | exact _root_.solution H hH Hs hHs hconv C hC e ρ he z₀ hz₀ r hr hrρ η hη
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
