import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem sdu_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private theorem sdu_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

private theorem sdu_dot_j0_j0 (u v : V 1) : dot (j0 u) (j0 v) = dot u v := by
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (j0 v : Fin 4 → ℝ) k) =
    ∑ k : Fin 4, (u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [j0]
  ring

private theorem sdu_liouville_reeb (H : V 1 → ℝ) (x : V 1) (hx : 0 < fderiv ℝ H x x) :
    liouvilleCLM x (reeb H x) = 1 := by
  have h : liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
    unfold liouville omega0 hamVF
    rw [sdu_dot_j0_j0, sdu_clm_apply (fderiv ℝ H x) x]; rfl
  unfold reeb
  rw [map_smul, sdu_liouvilleCLM_apply, smul_eq_mul, inv_mul_cancel₀]
  rw [h]; positivity

/-- A curve inside the image of a periodic Reeb orbit has its velocity on the Reeb line. -/
private theorem sdu_tangent (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (γ : ℝ → V 1) (γ' : V 1) (θ₀ : ℝ) (hγ : HasDerivAt γ γ' θ₀) (hmem : ∀ θ, γ θ ∈ Set.range Q.x)
    (h0 : γ' ≠ 0) : liouville (γ θ₀) γ' ≠ 0 := by
  have hch : ∀ θ, ∃ τ ∈ Set.Icc 0 Q.T, Q.x τ = γ θ := by
    intro θ
    obtain ⟨t, ht⟩ := hmem θ
    obtain ⟨s, hs, hs'⟩ := Function.Periodic.exists_mem_Ico₀ (f := Q.x) Q.periodic Q.T_pos t
    exact ⟨s, Set.Ico_subset_Icc_self hs, by rw [← hs', ht]⟩
  choose τ hτ hτx using hch
  let θ : ℕ → ℝ := fun k => θ₀ + 1 / ((k : ℝ) + 1)
  have hθ : Tendsto θ atTop (𝓝 θ₀) := by
    simpa [θ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add θ₀
  have hθne : ∀ k, θ k ≠ θ₀ := fun k => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    simp only [θ]; linarith
  obtain ⟨σ, -, φ, hφ, hσ⟩ := isCompact_Icc.tendsto_subseq (fun k => hτ (θ k))
  have hθφ := hθ.comp hφ.tendsto_atTop
  have hxσ : Q.x σ = γ θ₀ := by
    have h1 := ((Q.hasDerivAt σ).continuousAt.tendsto).comp hσ
    have h2 := hγ.continuousAt.tendsto.comp hθφ
    refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
    simp [hτx]
  have hR := Q.hasDerivAt σ
  rw [hxσ] at hR
  set x := γ θ₀ with hx
  have hxS : H x = 1 := by rw [← hxσ]; exact Q.mem σ
  have hone := sdu_liouville_reeb H x (hH.2.2 x hxS)
  set L := liouvilleCLM x
  -- slopes along the orbit and along the curve
  have hD : Tendsto (fun k => dslope Q.x σ (τ (θ (φ k)))) atTop (𝓝 (reeb H x)) := by
    have hc : ContinuousAt (dslope Q.x σ) σ := continuousAt_dslope_same.2 hR.differentiableAt
    have := hc.tendsto.comp hσ
    rwa [dslope_same, hR.deriv] at this
  have hE : Tendsto (fun k => dslope γ θ₀ (θ (φ k))) atTop (𝓝 γ') := by
    have hc : ContinuousAt (dslope γ θ₀) θ₀ := continuousAt_dslope_same.2 hγ.differentiableAt
    have := hc.tendsto.comp hθφ
    rwa [dslope_same, hγ.deriv] at this
  have hLD := (L.continuous.tendsto _).comp hD
  have hLE := (L.continuous.tendsto _).comp hE
  rw [hone] at hLD
  have hlim := (hLE.div hLD one_ne_zero).smul hD
  rw [div_one] at hlim
  have heq : γ' = L γ' • reeb H x := by
    refine tendsto_nhds_unique hE (hlim.congr' ?_)
    filter_upwards [hLD.eventually_ne one_ne_zero] with k hk
    simp only [Function.comp_apply] at hk
    simp only [Pi.div_apply, Function.comp_apply]
    have e1 : (τ (θ (φ k)) - σ) • dslope Q.x σ (τ (θ (φ k))) =
        (θ (φ k) - θ₀) • dslope γ θ₀ (θ (φ k)) := by
      rw [sub_smul_dslope, sub_smul_dslope, hτx, hxσ]
    have hne : θ (φ k) - θ₀ ≠ 0 := sub_ne_zero.2 (hθne _)
    have e2 : dslope γ θ₀ (θ (φ k)) =
        ((θ (φ k) - θ₀)⁻¹ * (τ (θ (φ k)) - σ)) • dslope Q.x σ (τ (θ (φ k))) := by
      rw [mul_smul, e1, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [e2, map_smul, smul_eq_mul, mul_div_assoc, div_self hk, mul_one]
  intro hz
  rw [← sdu_liouvilleCLM_apply] at hz
  exact h0 (by rw [heq, hz, zero_smul])

private theorem sdu_injOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f f' x) (hi : Function.Injective f') :
    ∃ δ > 0, Set.InjOn f (Metric.ball x δ) := by
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith (𝕜 := ℝ) (f' : E →ₗ[ℝ] F)
    (LinearMap.ker_eq_bot.mpr hi)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlow : ∀ v : E, ‖v‖ ≤ K * ‖f' v‖ := by
    intro v
    have := hanti.le_mul_dist v 0
    simpa [dist_zero_right] using this
  have hc : (0 : ℝ) < 1 / (2 * K) := by positivity
  have hev := (hasStrictFDerivAt_iff_isLittleO.mp hf).def hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  have hmem : ((a, b) : E × E) ∈ Metric.ball ((x, x) : E × E) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)
  have h1 := hball _ hmem
  simp only [hab, sub_self, zero_sub, norm_neg] at h1
  have h2 := hlow (a - b)
  have h3 : K * ‖f' (a - b)‖ ≤ K * (1 / (2 * K) * ‖a - b‖) :=
    mul_le_mul_of_nonneg_left h1 hK'.le
  have h4 : K * (1 / (2 * K) * ‖a - b‖) = ‖a - b‖ / 2 := by
    field_simp
  have h5 : ‖a - b‖ ≤ 0 := by
    have := norm_nonneg (a - b)
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h5)

/-- A disk in `S` that is embedded on the closed unit disk extends slightly beyond it inside `S`. -/
private theorem sdu_extend (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (f : ℂ → V 1)
    (hf : ContDiff ℝ ∞ f) (hS : Set.MapsTo f (closedBall 0 1) (energySurface H))
    (hinj : Set.InjOn f (closedBall 0 1))
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ f z)) :
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsEmbeddedDisk H e ρ ∧ Set.EqOn e f (closedBall 0 1) := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0 := by
    intro z hz h
    have h1 : H (f z) = 1 := hS hz
    have := hH.2.2 _ h1
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  let g : ℂ → V 1 := fun z => proj H (f z)
  have hgd : ∀ z, f z ≠ 0 → ContDiffAt ℝ ∞ g z := fun z hz =>
    (contDiffAt_aCoord_proj H hH (f z) hz).2.comp z hf.contDiffAt
  have hgf : Set.EqOn g f (closedBall 0 1) := fun z hz => by
    simpa using proj_smul_eq_of_mem_energySurface H hH (f z) (hS hz) 1 one_pos
  have hgi : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ g z) := by
    intro z hz
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
      uniqueDiffOn_convex (convex_closedBall _ _)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ z hz
    have h1 := ((hgd z (hne z hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : ℂ) 1)
    have h2 := (hf.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : ℂ) 1)
    rw [hu.eq h1 (h2.congr hgf (hgf hz))]
    exact himm z hz
  obtain ⟨t, ht, htinj⟩ := Set.InjOn.exists_mem_nhdsSet (f := g) (s := closedBall (0 : ℂ) 1)
    (hinj.congr hgf.symm) (isCompact_closedBall _ _)
    (fun z hz => (hgd z (hne z hz)).continuousAt)
    (fun z hz => by
      obtain ⟨δ, hδ, h⟩ := sdu_injOn_ball
        ((hgd z (hne z hz)).hasStrictFDerivAt (by simp)) (hgi z hz)
      exact ⟨_, ball_mem_nhds z hδ, h⟩)
  have ht2 : {z | f z ≠ 0} ∈ 𝓝ˢ (closedBall (0 : ℂ) 1) :=
    mem_nhdsSet_iff_forall.2 fun z hz => hf.continuous.continuousAt.eventually_ne (hne z hz)
  have ht3 : {z | Function.Injective (fderiv ℝ g z)} ∈ 𝓝ˢ (closedBall (0 : ℂ) 1) := by
    refine mem_nhdsSet_iff_forall.2 fun z hz => ?_
    have hc : ContinuousAt (fderiv ℝ g) z :=
      ((hgd z (hne z hz)).fderiv_right (m := 0) (by simp)).continuousAt
    exact hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds (hgi z hz))
  obtain ⟨U, hUo, hU, hUt⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (inter_mem ht ht2) ht3)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hUo hU
  have hb : ∀ z : ℂ, ‖z‖ < 1 + δ → z ∈ t ∧ f z ≠ 0 ∧ Function.Injective (fderiv ℝ g z) := by
    intro z hz
    have : z ∈ thickening δ (closedBall (0 : ℂ) 1) := by
      rw [thickening_closedBall hδ zero_le_one]; simpa [add_comm] using hz
    have := hUt (hδU this)
    exact ⟨this.1.1, this.1.2, this.2⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 3, 1 + δ / 2, by positivity, by linarith⟩
  let e : ℂ → V 1 := fun z => χ z • g z
  have heq : ∀ z ∈ closedBall (0 : ℂ) (1 + δ / 3), e z = g z := fun z hz => by
    simp only [e]; rw [χ.one_of_mem_closedBall hz, one_smul]
  have hev : ∀ z ∈ ball (0 : ℂ) (1 + δ / 3), e =ᶠ[𝓝 z] g := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using heq w (ball_subset_closedBall hw)
  refine ⟨e, 1 + δ / 3, ⟨?_, by linarith, ?_, ?_, ?_⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 1 + δ
    · exact χ.contDiff.contDiffAt.smul (hgd z (hb z hz).2.1)
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        simp only [mem_closedBall, dist_zero_right, not_le]
        change 1 + δ / 2 < ‖z‖
        linarith [not_lt.1 hz]
      have h0 : e =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
        simp only [e]; rw [hw]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro z hz
    rw [heq z (ball_subset_closedBall hz)]
    have hz' : ‖z‖ < 1 + δ := by have := mem_ball_zero_iff.1 hz; linarith
    exact proj_mem_energySurface H hH _ (hb z hz').2.1
  · intro z hz w hw hzw
    rw [heq z (ball_subset_closedBall hz), heq w (ball_subset_closedBall hw)] at hzw
    have hz' : ‖z‖ < 1 + δ := by have := mem_ball_zero_iff.1 hz; linarith
    have hw' : ‖w‖ < 1 + δ := by have := mem_ball_zero_iff.1 hw; linarith
    exact htinj (hb z hz').1 (hb w hw').1 hzw
  · intro z hz
    rw [(hev z hz).fderiv_eq]
    have hz' : ‖z‖ < 1 + δ := by have := mem_ball_zero_iff.1 hz; linarith
    exact (hb z hz').2.2
  · intro z hz
    rw [heq z (closedBall_subset_closedBall (by linarith) hz), hgf hz]

/-- Orienting the boundary. -/
private theorem sdu_orient (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (hb : e '' sphere 0 1 = Set.range Q.x) :
    ∃ e' : ℂ → V 1, IsSpanningDisk H (Set.range Q.x) e' ρ := by
  let c : ℂ → ℝ := fun z => liouville (e z) (fderiv ℝ e z (Complex.I * z))
  have hc : Continuous c := by
    have h1 : Continuous fun z => fderiv ℝ e z (Complex.I * z) :=
      (he.1.continuous_fderiv (by simp)).clm_apply (by fun_prop)
    have h2 := he.1.continuous
    have : Continuous fun q : V 1 × V 1 => liouville q.1 q.2 := by
      unfold liouville omega0 dot
      refine Continuous.div_const (continuous_finset_sum _ fun k _ => Continuous.mul ?_ (by fun_prop)) _
      unfold j0
      split_ifs <;> fun_prop
    exact this.comp (h2.prodMk h1)
  have hne : ∀ z ∈ sphere (0 : ℂ) 1, c z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    let γ : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I)
    have hγ0 : γ (Complex.arg z) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz1, Complex.ofReal_one, one_mul] at this
    have hγd : HasDerivAt γ (Complex.I * z) (Complex.arg z) := by
      have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) Complex.I (Complex.arg z) := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := Complex.arg z)).mul_const Complex.I
      have h2 := h1.cexp
      change HasDerivAt γ (γ (Complex.arg z) * Complex.I) _ at h2
      rwa [hγ0, mul_comm] at h2
    have hd : HasFDerivAt e (fderiv ℝ e z) (γ (Complex.arg z)) := by
      rw [hγ0]; exact (he.1.differentiable (by simp) z).hasFDerivAt
    have h := sdu_tangent H hH Q (e ∘ γ) _ (Complex.arg z) (hd.comp_hasDerivAt _ hγd)
      (fun θ => by
        rw [← hb]
        exact ⟨γ θ, by simp [γ, Complex.norm_exp_ofReal_mul_I], rfl⟩)
      (fun h0 => by
        have hi := he.2.2.2.2 z (by simpa [hz1] using he.2.1)
        have := hi (h0.trans (map_zero _).symm)
        have hz0 : z = 0 := by simpa using this
        rw [hz0] at hz1; simp at hz1)
    simpa [c, hγ0] using h
  by_cases hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < c z
  · exact ⟨e, he, hb, hpos⟩
  push_neg at hpos
  obtain ⟨z₁, hz₁, hc₁⟩ := hpos
  have hneg : ∀ z ∈ sphere (0 : ℂ) 1, c z < 0 := by
    intro z hz
    by_contra h
    have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
      isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
    obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value hz₁ hz hc.continuousOn ⟨hc₁, not_lt.1 h⟩
    exact hne w hw hw0
  let κ : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hκ : ∀ z, κ z = (starRingEnd ℂ) z := fun z => rfl
  have hκn : ∀ z, ‖κ z‖ = ‖z‖ := fun z => by rw [hκ, RCLike.norm_conj]
  have hκi : Function.Injective κ := Complex.conjCLE.injective
  have hκb : ∀ z, z ∈ ball (0 : ℂ) ρ → κ z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff, hκn]; simpa using hz
  have hfd : ∀ z, fderiv ℝ (e ∘ κ) z = (fderiv ℝ e (κ z)).comp κ := fun z =>
    ((he.1.differentiable (by simp) (κ z)).hasFDerivAt.comp z κ.hasFDerivAt).fderiv
  refine ⟨e ∘ κ, ⟨he.1.comp κ.contDiff, he.2.1, fun z hz => he.2.2.1 (hκb z hz), ?_, ?_⟩, ?_, ?_⟩
  · intro z hz w hw h
    exact hκi (he.2.2.2.1 (hκb z hz) (hκb w hw) h)
  · intro z hz
    rw [hfd]
    exact (he.2.2.2.2 _ (hκb z hz)).comp hκi
  · rw [← hb, Set.image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm, hκn]; simpa using hw
    · intro hz
      exact ⟨κ z, by rw [mem_sphere_zero_iff_norm, hκn]; simpa using hz, by simp [hκ]⟩
  · intro z hz
    have hz' : κ z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hκn]; simpa using hz
    have h := hneg _ hz'
    have e1 : κ (Complex.I * z) = -(Complex.I * κ z) := by simp [hκ]
    rw [hfd, ContinuousLinearMap.comp_apply, e1, map_neg, ← sdu_liouvilleCLM_apply, map_neg,
      sdu_liouvilleCLM_apply]
    exact neg_pos.2 h

private theorem sdu_main (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hu : HryniewiczCriterion.IsUnknotted H₀ P) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ := by
  intro H
  have hH : IsStrictlyStarShapedLevel H := (periodicOrbit_bridge H₀).1.2 hH₀
  obtain ⟨Q, hQ, -⟩ := ((periodicOrbit_bridge H₀).2 hH₀).1 P
  change Set.range Q.x = Set.range fun τ => ofR4 (P.x τ) at hQ
  obtain ⟨f, ⟨hf, hfi, hfd⟩, hfS, hfb⟩ := hu
  let A : ℂ →L[ℝ] HryniewiczCriterion.Plane :=
    ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]
  let B : HryniewiczCriterion.R4 →L[ℝ] V 1 :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)
  have hA0 : ∀ z, A z 0 = z.re := fun z => rfl
  have hA1 : ∀ z, A z 1 = z.im := fun z => rfl
  have hB : ∀ x, B x = ofR4 x := fun x => rfl
  have hAi : Function.Injective A := fun z w h => Complex.ext (congrFun h 0) (congrFun h 1)
  have hBi : Function.Injective B := fun x y h => by
    funext k
    exact congrFun h (Fin.cast (by norm_num) k)
  have hsq : ∀ z, A z 0 ^ 2 + A z 1 ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [hA0, hA1, Complex.sq_norm, Complex.normSq_apply]; ring
  have hAD : ∀ z ∈ closedBall (0 : ℂ) 1, A z ∈ HryniewiczCriterion.closedUnitDisk := fun z hz => by
    change A z 0 ^ 2 + A z 1 ^ 2 ≤ 1
    rw [hsq]
    exact pow_le_one₀ (norm_nonneg _) (by simpa using hz)
  let g : ℂ → V 1 := fun z => B (f (A z))
  have hg : ContDiff ℝ ∞ g := B.contDiff.comp (hf.comp A.contDiff)
  have hgd : ∀ z, fderiv ℝ g z = B.comp ((fderiv ℝ f (A z)).comp A) := fun z =>
    (B.hasFDerivAt.comp z ((hf.differentiable (by simp) (A z)).hasFDerivAt.comp z
      A.hasFDerivAt)).fderiv
  obtain ⟨e, ρ, he, hef⟩ := sdu_extend H hH g hg
    (fun z hz => hfS ⟨A z, hAD z hz, rfl⟩)
    (fun z hz w hw h => hAi (hfi (hAD z hz) (hAD w hw) (hBi h)))
    (fun z hz => by
      rw [hgd]
      exact hBi.comp ((hfd _ (hAD z hz)).comp hAi))
  have hb : e '' sphere 0 1 = Set.range Q.x := by
    rw [(hef.mono sphere_subset_closedBall).image_eq, hQ]
    have hsph : A '' sphere 0 1 = HryniewiczCriterion.unitCircle := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        change A z 0 ^ 2 + A z 1 ^ 2 = 1
        rw [hsq, show ‖z‖ = 1 by simpa using hz, one_pow]
      · intro hu
        have hAu : A ⟨u 0, u 1⟩ = u := by
          funext k; fin_cases k <;> rfl
        refine ⟨⟨u 0, u 1⟩, ?_, hAu⟩
        have h1 := hsq ⟨u 0, u 1⟩
        rw [hAu] at h1
        have h2 : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
        rw [h2] at h1
        rw [mem_sphere_zero_iff_norm]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1.symm
    have : g '' sphere 0 1 = B '' (f '' (A '' sphere 0 1)) := by
      rw [Set.image_image, Set.image_image]
    rw [this, hsph, hfb]
    change B '' Set.range P.x = _
    rw [← Set.range_comp]; rfl
  obtain ⟨e', he'⟩ := sdu_orient H hH Q e ρ he hb
  exact ⟨e', ρ, hQ ▸ he'⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hu : HryniewiczCriterion.IsUnknotted H₀ P) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ :=
  sdu_main H₀ hH₀ P hu

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), § 3.1. An unknotted periodic orbit of a strictly star-shaped level, transported to `V 1`
by `ofR4`, has a spanning disk parametrized slightly beyond its boundary, with the boundary oriented by `λ₀`. -/
theorem exists_spanningDisk_of_isUnknotted (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hu : HryniewiczCriterion.IsUnknotted H₀ P) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∃ (e : ℂ → V 1) (ρ : ℝ), IsSpanningDisk H (Set.range fun τ => ofR4 (P.x τ)) e ρ := by
  first
  | exact _root_.solution H₀ hH₀ P hu
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
