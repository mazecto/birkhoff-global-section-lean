import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_mono
import Theorems.Thm_FiniteEnergyPlane_exists_intersection_of_tendstoCInftyLocOn
import Theorems.Thm_FiniteEnergyPlane_exists_holomorphic_eqOn_of_accPt_intersection
import Theorems.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_isDiskCurve
import Theorems.Thm_FiniteEnergyPlane_eventually_dlambdaDensity_ne_zero_of_isPreconnected
import Theorems.Thm_FiniteEnergyPlane_fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
import Theorems.Thm_JHolomorphic_injective_fderiv_of_tendstoCInftyLocOn_of_injOn

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma pd_isOpen (Γ : Finset ℂ) : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  isOpen_ball.sdiff Γ.finite_toSet.isClosed

private lemma pd_sub (Γ : Set ℂ) : ball (0 : ℂ) 1 \ Γ ⊆ closedBall 0 1 \ Γ :=
  Set.sdiff_subset_sdiff_left ball_subset_closedBall

private lemma pd_isPathConnected_ball_diff (Γ : Set ℂ) (hΓ : Γ.Countable) :
    IsPathConnected (ball (0 : ℂ) 1 \ Γ) := by
  set h := (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) with hh
  set ψ : ℂ → ℂ := fun x => (h x : ℂ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp h.continuous
  have hψinj : Function.Injective ψ := fun x y hxy => h.injective (Subtype.ext hxy)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hG := (hΓ.preimage hψinj).isPathConnected_compl_of_one_lt_rank hrank
  have himg : ψ '' (ψ ⁻¹' Γ)ᶜ = ball (0 : ℂ) 1 \ Γ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(h x).2, hx⟩
    · rintro ⟨hy, hyΓ⟩
      refine ⟨h.symm ⟨y, hy⟩, ?_, ?_⟩
      · show ψ (h.symm ⟨y, hy⟩) ∉ Γ
        simp only [hψ, Homeomorph.apply_symm_apply]; exact hyΓ
      · simp only [hψ, Homeomorph.apply_symm_apply]
  rw [← himg]
  exact hG.image hψc

private lemma pd_loop_norm (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

private lemma pd_loop_mem {Γ : Finset ℂ} (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (t : ℝ) :
    ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := by
  refine ⟨by rw [mem_closedBall_zero_iff, pd_loop_norm], fun h => ?_⟩
  have := mem_ball_zero_iff.1 (hΓ h)
  rw [pd_loop_norm] at this; exact lt_irrefl _ this

private lemma pd_loop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))

private lemma pd_loop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  unfold ccwLoop
  rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma pd_loop_surj {z : ℂ} (hz : ‖z‖ = 1) : ccwLoop 1 (Complex.arg z / (2 * π)) = z := by
  unfold ccwLoop
  have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
    congr 1; field_simp
  rw [this]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

/-- On the open disk the two notions of `C^∞_loc` convergence agree. -/
private lemma pd_interior {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) :
    JHolomorphic.TendstoCInftyLocOn f g (ball 0 1 \ N) := by
  intro K hK hKc m
  have key : ∀ (F : ℂ → V 1), ∀ z ∈ K, iteratedFDerivWithin ℝ m F (closedBall 0 1) z =
      iteratedFDeriv ℝ m F z := by
    intro F z hz
    have h1 : (closedBall (0 : ℂ) 1) =ᶠ[𝓝 z] (Set.univ : Set ℂ) :=
      eventuallyEq_univ.2 (closedBall_mem_nhds_of_mem (hK hz).1)
    rw [iteratedFDerivWithin_congr_set h1, iteratedFDerivWithin_univ]
  exact ((h K (hK.trans (pd_sub N)) hKc m).congr
    (Eventually.of_forall fun ν z hz => key _ z hz)).congr_right fun z hz => key _ z hz

/-- `C⁰` part of the convergence, as distances. -/
private lemma pd_unif {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N K : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) (hK : K ⊆ closedBall 0 1 \ N)
    (hKc : IsCompact K) : TendstoUniformlyOn f g atTop K := by
  have h0 := h K hK hKc 0
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε] with n hn z hz
  have := hn z hz
  simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp, LinearIsometryEquiv.dist_map]
    using this

private lemma pd_pointwise {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) {z : ℂ} (hz : z ∈ closedBall 0 1 \ N) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) :=
  (pd_unif h (Set.singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
    (Set.mem_singleton z)


/-- Pointwise convergence and convergence of first derivatives. -/
private theorem pd_conv_pointwise {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) {z : X} (hz : z ∈ O) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) ∧
      Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ g z)) := by
  have hsub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 hz
  have h0 := (hc {z} hsub isCompact_singleton 0).tendsto_at (Set.mem_singleton z)
  have h1 := (hc {z} hsub isCompact_singleton 1).tendsto_at (Set.mem_singleton z)
  constructor
  · have := (continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _ |>.comp h0
    simpa [Function.comp_def] using this
  · have := (continuousMultilinearCurryFin1 ℝ X Y).continuous.tendsto _ |>.comp h1
    have e : ∀ F : X → Y, continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 F z) =
        fderiv ℝ F z := by
      intro F; ext v; simp [iteratedFDeriv_one_apply]
    simpa [Function.comp_def, e] using this


end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A complex linear map from `ℂ` is injective unless it vanishes. -/
private lemma pd_inj_of_ne_zero (L : ℂ →L[ℝ] V 1) (J : V 1 →L[ℝ] V 1)
    (hL : ∀ ν : ℂ, L (Complex.I * ν) = J (L ν)) (h0 : L ≠ 0) : Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun ν hν => ?_
  by_contra hne
  apply h0
  ext1 μ
  have h1 : μ = (μ / ν).re • ν + (μ / ν).im • (Complex.I * ν) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hne]
  rw [h1, map_add, map_smul, map_smul, hL, hν]
  simp

private lemma pd_uniqueDiffOn (Γ : Finset ℂ) : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1 \ (Γ : Set ℂ)) := by
  have : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  exact this.inter Γ.finite_toSet.isClosed.isOpen_compl

private lemma pd_fderivWithin_eq (Γ : Finset ℂ) (v : ℂ → V 1) {z : ℂ} (hz : z ∉ (Γ : Set ℂ)) :
    fderivWithin ℝ v (closedBall 0 1 \ (Γ : Set ℂ)) z = fderivWithin ℝ v (closedBall 0 1) z :=
  fderivWithin_inter (Γ.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)

/-- Local injectivity, up to the boundary, of a map with injective derivative. -/
private lemma pd_localInj (Γ : Finset ℂ) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ (Γ : Set ℂ))) (p : ℂ)
    (hp : p ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ))
    (hi : Function.Injective (fderivWithin ℝ v (closedBall 0 1) p)) :
    ∃ ε > 0, Set.InjOn v (ball p ε ∩ (closedBall 0 1 \ (Γ : Set ℂ))) := by
  set S : Set ℂ := closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) with hS
  set L := fderivWithin ℝ v S p with hL
  have hLi : Function.Injective L := by rw [hL, pd_fderivWithin_eq Γ v hp.2]; exact hi
  obtain ⟨K, hK, hKL⟩ := LinearMap.exists_antilipschitzWith (L : ℂ →ₗ[ℝ] V 1)
    (LinearMap.ker_eq_bot.2 hLi)
  have hcont : ContinuousOn (fderivWithin ℝ v S) S :=
    hv.continuousOn_fderivWithin (pd_uniqueDiffOn Γ) (by simp)
  have hKr : (0 : ℝ) < K := hK
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hcont p hp) (1 / (2 * K)) (by positivity)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.isOpen_iff.1 Γ.finite_toSet.isClosed.isOpen_compl p hp.2
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  have hset : ball p (min ε₁ ε₂) ∩ S = ball p (min ε₁ ε₂) ∩ closedBall 0 1 := by
    ext y
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h2 (ball_subset_ball (min_le_right _ _) h.1)⟩⟩
  have hconv : Convex ℝ (ball p (min ε₁ ε₂) ∩ S) := by
    rw [hset]; exact (convex_ball _ _).inter (convex_closedBall _ _)
  intro x hx y hy hxy
  have h3 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := v)
    (f' := fderivWithin ℝ v S) (φ := L) (C := 1 / (2 * K))
    (fun w hw => ((hv.differentiableOn (by simp) w hw.2).hasFDerivWithinAt).mono
      Set.inter_subset_right)
    (fun w hw => by
      have := h1 hw.2 (ball_subset_ball (min_le_left _ _) hw.1)
      rw [dist_eq_norm] at this
      exact this.le) hx hy
  rw [hxy, sub_self, zero_sub, norm_neg] at h3
  have h4 := hKL.le_mul_dist y x
  rw [dist_eq_norm, dist_eq_norm] at h4
  have h5 : ‖L (y - x)‖ = ‖(L : ℂ →ₗ[ℝ] V 1) y - (L : ℂ →ₗ[ℝ] V 1) x‖ := by simp [map_sub]
  rw [← h5] at h4
  have h6 : (K : ℝ) * ‖L (y - x)‖ ≤ ‖y - x‖ / 2 := by
    calc (K : ℝ) * ‖L (y - x)‖ ≤ K * (1 / (2 * K) * ‖y - x‖) := by gcongr
      _ = ‖y - x‖ / 2 := by field_simp
  have h7 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h7)).symm

/-- A set each of whose points has a neighbourhood meeting it in at most one point is countable. -/
private lemma pd_countable_of_subsingleton (S : Set ℂ)
    (h : ∀ z ∈ S, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ (S ∩ U).Subsingleton) : S.Countable := by
  classical
  choose! U hUo hzU hsub using h
  obtain ⟨T, hTS, hTc, hTcov⟩ := TopologicalSpace.isOpen_biUnion_countable S U fun z hz => hUo z hz
  have hcov : S ⊆ ⋃ t ∈ T, S ∩ U t := by
    intro z hz
    have : z ∈ ⋃ t ∈ S, U t := Set.mem_biUnion hz (hzU z hz)
    rw [← hTcov] at this
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 this
    exact Set.mem_biUnion ht ⟨hz, hzt⟩
  exact (hTc.biUnion fun t ht => (hsub t (hTS ht)).countable).mono hcov

private lemma pd_fderivWithin_interior (v : ℂ → V 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderivWithin ℝ v (closedBall 0 1) z = fderiv ℝ v z :=
  fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)

/-- The derivative of a disk curve, boundary included, is injective wherever it is nonzero. -/
private lemma pd_diskCurve_inj {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)
    {J : V 1 → V 1 →L[ℝ] V 1} (hJ : IsCompatibleXiStructure H J) {e : ℂ → V 1} {z₀ : ℂ} {A : Set ℂ}
    {Γ : Finset ℂ} {v : ℂ → V 1} (hv : IsDiskCurve H J e z₀ A Γ v) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ)) (h0 : fderivWithin ℝ v (closedBall 0 1) z ≠ 0) :
    Function.Injective (fderivWithin ℝ v (closedBall 0 1) z) := by
  obtain ⟨⟨-, hJc, hJJ⟩, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  exact pd_inj_of_ne_zero _ (Jtilde H J (v z))
    (fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff (Jtilde H J) Γ v (hv.2.1.of_le (by simp))
      (fun w hw => hJc.continuousOn.continuousAt (isOpen_ne.mem_nhds (hv.2.2.1 w hw)))
      (fun w hw => hJJ _ (hv.2.2.1 w hw)) hv.2.2.2.1 z hz) h0

/-- Behaviour of a disk curve along the unit circle. -/
private theorem pd_boundary_embedded (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (hed : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (K : Set ℂ) (hK₁ : K ⊆ ball 0 ρ) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hv : IsDiskCurve H J e z₀ K Γ v) (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ K v c)
    (hinj : Set.InjOn c (Set.Ico 0 1))
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot) :
    (∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), aCoord H (v z) < 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, aCoord H (v z) = 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, Function.Injective (fderivWithin ℝ v (closedBall 0 1) z)) ∧
      Set.InjOn v (sphere (0 : ℂ) 1) := by
  obtain ⟨hneg, hpos, -⟩ := aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ hed z₀ K
    hK₁ Γ v hv hΓ
  have himmt : ∀ t : ℝ, Function.Injective (fderivWithin ℝ v (closedBall 0 1) (ccwLoop 1 t)) := by
    intro t
    refine pd_diskCurve_inj hH hJ hv (pd_loop_mem hv.1 t) fun h0 => ?_
    have h1 : HasFDerivWithinAt v (fderivWithin ℝ v (closedBall 0 1) (ccwLoop 1 t))
        (closedBall 0 1 \ (Γ : Set ℂ)) (ccwLoop 1 t) := by
      rw [← pd_fderivWithin_eq Γ v (pd_loop_mem hv.1 t).2]
      exact (hv.2.1.differentiableOn (by simp) _ (pd_loop_mem hv.1 t)).hasFDerivWithinAt
    have h2 : HasDerivAt (ccwLoop 1) (deriv (ccwLoop 1) t) t :=
      (pd_loop_contDiff.differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt (fun s => v (ccwLoop 1 s))
        (fderivWithin ℝ v (closedBall 0 1) (ccwLoop 1 t) (deriv (ccwLoop 1) t)) t :=
      h1.comp_hasDerivAt t h2 (Eventually.of_forall fun s => pd_loop_mem hv.1 s)
    have h4 := hpos t
    rw [h3.deriv, h0] at h4
    simp [liouville, omega0, dot] at h4
  refine ⟨hneg, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := hc.1 (Complex.arg z / (2 * π))
    rw [pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)] at h1
    rw [h1.2]
    exact aCoord_eq_zero_of_mem_energySurface H hH _ (hed.2.2.1 (hK₁ h1.1))
  · intro z hz
    rw [← pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    exact himmt _
  · have hfr : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1, ccwLoop 1 t = z := by
      intro z hz
      refine ⟨Int.fract (Complex.arg z / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      have h1 := pd_loop_periodic.sub_int_mul_eq (x := Complex.arg z / (2 * π))
        ⌊Complex.arg z / (2 * π)⌋
      rw [mul_one] at h1
      rw [Int.fract, h1, pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := hfr x hx
    obtain ⟨t, ht, rfl⟩ := hfr y hy
    have h1 : c s = c t := hed.2.2.2.1 (hK₁ (hc.1 s).1) (hK₁ (hc.1 t).1) (by
      rw [← (hc.1 s).2, ← (hc.1 t).2]; exact hxy)
    rw [hinj hs ht h1]

/-- Limits of partner points. -/
private lemma pd_partner_limit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ (Γ : Set ℂ)))
    (hv0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), v z ≠ 0)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot)
    (hneg : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), aCoord H (v z) < 0)
    (hzero : ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (v z) = 0)
    (z w : ℕ → ℂ) (hz : ∀ n, z n ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ))
    (hw : ∀ n, w n ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ)) (hzw : ∀ n, v (w n) = v (z n)) (p : ℂ)
    (hp : p ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ)) (hlim : Tendsto z atTop (𝓝 p)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ q ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ),
      Tendsto (fun n => w (ψ n)) atTop (𝓝 q) ∧ v q = v p ∧
      (p ∈ ball (0 : ℂ) 1 ↔ q ∈ ball (0 : ℂ) 1) := by
  obtain ⟨q, hq, ψ, hψ, hψq⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (fun n => ball_subset_closedBall (hw n).1)
  have hzψ : Tendsto (fun n => z (ψ n)) atTop (𝓝 p) := hlim.comp hψ.tendsto_atTop
  have hvz : Tendsto (fun n => v (z (ψ n))) atTop (𝓝 (v p)) :=
    (hv.continuousOn p hp).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hzψ, Eventually.of_forall fun n => pd_sub _ (hz _)⟩)
  have haz : Tendsto (fun n => aCoord H (v (z (ψ n)))) atTop (𝓝 (aCoord H (v p))) :=
    (contDiffAt_aCoord_proj H hH (v p) (hv0 p hp)).1.continuousAt.tendsto.comp hvz
  have hqΓ : q ∉ (Γ : Set ℂ) := by
    intro hqΓ
    have h1 : Tendsto (fun n => w (ψ n)) atTop (𝓝[≠] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hψq, Eventually.of_forall fun n h => (hw (ψ n)).2 (by
        have : w (ψ n) = q := h
        rw [this]; exact hqΓ)⟩
    have h2 := (hΓ q (Finset.mem_coe.1 hqΓ)).comp h1
    simp only [Function.comp_def, hzw] at h2
    exact not_tendsto_atBot_of_tendsto_nhds haz h2
  have hq' : q ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := ⟨hq, hqΓ⟩
  have hvw : Tendsto (fun n => v (w (ψ n))) atTop (𝓝 (v q)) :=
    (hv.continuousOn q hq').tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hψq, Eventually.of_forall fun n => pd_sub _ (hw _)⟩)
  simp only [hzw] at hvw
  have hvq : v q = v p := tendsto_nhds_unique hvw hvz
  have hsph : ∀ x ∈ closedBall (0 : ℂ) 1, x ∉ ball (0 : ℂ) 1 → x ∈ sphere (0 : ℂ) 1 := by
    intro x hx hxb
    rw [mem_ball_zero_iff, not_lt] at hxb
    exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx) hxb)
  refine ⟨ψ, hψ, q, hq', hψq, hvq, fun h => ?_, fun h => ?_⟩
  · by_contra hcon
    have h1 := hneg p ⟨h, hp.2⟩
    rw [← hvq, hzero q (hsph q hq hcon)] at h1
    exact lt_irrefl _ h1
  · by_contra hcon
    have h1 := hneg q ⟨h, hqΓ⟩
    rw [hvq, hzero p (hsph p hp.1 hcon)] at h1
    exact lt_irrefl _ h1

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The points near which `v` has a second, continuously varying, preimage. -/
private def pdO (D : Set ℂ) (v : ℂ → V 1) : Set ℂ :=
  {z | ∃ ε > 0, ∃ φ : ℂ → ℂ, ball z ε ⊆ D ∧ ContinuousOn φ (ball z ε) ∧ φ z ≠ z ∧
    Set.MapsTo φ (ball z ε) D ∧ ∀ y ∈ ball z ε, v (φ y) = v y}

private lemma pdO_isOpen (D : Set ℂ) (v : ℂ → V 1) : IsOpen (pdO D v) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨ε, hε, φ, hD, hφ, hne, hmap, heq⟩
  have h1 : ∀ᶠ y in 𝓝 z, φ y - y ≠ 0 :=
    ((hφ.continuousAt (ball_mem_nhds z hε)).sub continuousAt_id).eventually_ne (sub_ne_zero.2 hne)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds z hε))
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨η, hη, hηs⟩ := Metric.isOpen_iff.1 isOpen_ball y (hδ' y hy).2
  exact ⟨η, hη, φ, hηs.trans hD, hφ.mono hηs, sub_ne_zero.1 (hδ' y hy).1, hmap.mono_left hηs,
    fun x hx => heq x (hηs hx)⟩

/-- A punctured disk curve that is embedded along the circle has no second branch through an open part of
itself, provided its critical points are countable in number. -/
private theorem pd_no_branch (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hΓb : (Γ : Set ℂ) ⊆ ball 0 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ (Γ : Set ℂ)))
    (hv0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), v z ≠ 0)
    (hfec : IsFiniteEnergyCurve H J (ball 0 1 \ (Γ : Set ℂ)) v)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot)
    (hneg : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), aCoord H (v z) < 0)
    (hzero : ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (v z) = 0)
    (himmb : ∀ z ∈ sphere (0 : ℂ) 1, Function.Injective (fderivWithin ℝ v (closedBall 0 1) z))
    (hinjb : Set.InjOn v (sphere (0 : ℂ) 1))
    (hinj : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), fderiv ℝ v z ≠ 0 →
      Function.Injective (fderiv ℝ v z))
    (hN : {z | z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) ∧ fderiv ℝ v z = 0}.Countable) :
    pdO (ball 0 1 \ (Γ : Set ℂ)) v = ∅ := by
  set D : Set ℂ := ball (0 : ℂ) 1 \ (Γ : Set ℂ) with hD
  have hDo : IsOpen D := pd_isOpen Γ
  have hDcl : D ⊆ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := pd_sub _
  set N : Set ℂ := {z | z ∈ D ∧ fderiv ℝ v z = 0} with hNdef
  have hloc : ∀ z ∈ D, fderiv ℝ v z ≠ 0 → ∃ ε > 0, Set.InjOn v (ball z ε ∩ D) := by
    intro z hz h0
    obtain ⟨ε, hε, h⟩ := pd_localInj Γ v hv z (hDcl hz) (by
      rw [pd_fderivWithin_interior v hz.1]; exact hinj z hz h0)
    exact ⟨ε, hε, h.mono (Set.inter_subset_inter_right _ hDcl)⟩
  -- the countable set of bad points
  set B : Set ℂ := {z | z ∈ D ∧ v z ∈ v '' N} with hB
  have hfib : ∀ y : V 1, {z | z ∈ D ∧ v z = y}.Countable := by
    intro y
    have h1 : {z | z ∈ D ∧ fderiv ℝ v z ≠ 0 ∧ v z = y}.Countable := by
      apply pd_countable_of_subsingleton
      intro z hz
      obtain ⟨ε, hε, h⟩ := hloc z hz.1 hz.2.1
      exact ⟨ball z ε, isOpen_ball, mem_ball_self hε, fun a ha b hb =>
        h ⟨ha.2, ha.1.1⟩ ⟨hb.2, hb.1.1⟩ (ha.1.2.2.trans hb.1.2.2.symm)⟩
    refine (h1.union hN).mono fun z hz => ?_
    by_cases h0 : fderiv ℝ v z = 0
    · exact Or.inr ⟨hz.1, h0⟩
    · exact Or.inl ⟨hz.1, h0, hz.2⟩
  have hBc : B.Countable := by
    refine (hN.biUnion fun p _ => hfib (v p)).mono ?_
    rintro z ⟨hz, p, hp, hpz⟩
    exact Set.mem_biUnion hp ⟨hz, hpz.symm⟩
  set X : Set ℂ := (Γ : Set ℂ) ∪ B with hX
  have hXc : X.Countable := Γ.finite_toSet.countable.union hBc
  set W : Set ℂ := ball (0 : ℂ) 1 \ X with hW
  have hWD : W ⊆ D := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
  have hWN : ∀ z ∈ W, ∀ q ∈ D, v q = v z → fderiv ℝ v q ≠ 0 := fun z hz q hq hqz h0 =>
    hz.2 (Or.inr ⟨hWD hz, q, ⟨hq, h0⟩, hqz⟩)
  have hWc : IsPreconnected W := (pd_isPathConnected_ball_diff X hXc).isConnected.isPreconnected
  have hdense : Dense Xᶜ := hXc.dense_compl ℝ
  have hWdense : ∀ G : Set ℂ, IsOpen G → (G ∩ ball 0 1).Nonempty → (G ∩ W).Nonempty := by
    intro G hG hne
    obtain ⟨y, hy, hyX⟩ := hdense.inter_open_nonempty _ (hG.inter isOpen_ball) hne
    exact ⟨y, hy.1, hy.2, hyX⟩
  -- the noncritical part
  set D' : Set ℂ := {z | z ∈ D ∧ fderiv ℝ v z ≠ 0} with hD'
  have hD'o : IsOpen D' := ((hv.mono hDcl).continuousOn_fderiv_of_isOpen hDo (by simp)).isOpen_inter_preimage
    hDo isOpen_ne
  have hD'D : D' ⊆ D := fun z hz => hz.1
  have hfec' : IsFiniteEnergyCurve H J D' v := (isFiniteEnergyCurve_mono H J _ _ v hfec hD'D).1
  by_contra hcon
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hcon
  have hxD : x ∈ D := by
    obtain ⟨ε, hε, -, h, -⟩ := hx
    exact h (mem_ball_self hε)
  have hcl : closure (pdO D v) ∩ W ⊆ pdO D v := by
    rintro z ⟨hzc, hzW⟩
    by_contra hzO
    obtain ⟨zs, hzs, hlim⟩ := mem_closure_iff_seq_limit.1 hzc
    choose ε hε φ hφD hφc hφne hφm hφe using hzs
    have hzsD : ∀ n, zs n ∈ D := fun n => hφD n (mem_ball_self (hε n))
    obtain ⟨ψ, hψ, q, hq, hψq, hvq, hiff⟩ := pd_partner_limit H hH Γ v hv hv0 hΓ hneg hzero zs
      (fun n => φ n (zs n)) hzsD (fun n => hφm n (mem_ball_self (hε n)))
      (fun n => hφe n _ (mem_ball_self (hε n))) z (hDcl (hWD hzW)) hlim
    have hqD : q ∈ D := ⟨hiff.1 hzW.1, hq.2⟩
    have hz' : z ∈ D' := ⟨hWD hzW, hWN z hzW z (hWD hzW) rfl⟩
    have hq' : q ∈ D' := ⟨hqD, hWN z hzW q hqD hvq⟩
    have hzψ : Tendsto (fun n => zs (ψ n)) atTop (𝓝 z) := hlim.comp hψ.tendsto_atTop
    have hqz : q ≠ z := by
      intro h
      rw [h] at hψq
      obtain ⟨δ, hδ, hi⟩ := hloc z hz'.1 hz'.2
      obtain ⟨n, h1, h2⟩ := ((hzψ.eventually (ball_mem_nhds z hδ)).and
        (hψq.eventually (ball_mem_nhds z hδ))).exists
      exact hφne (ψ n) (hi ⟨h2, hφm _ (mem_ball_self (hε _))⟩ ⟨h1, hzsD _⟩
        (hφe _ _ (mem_ball_self (hε _))))
    obtain ⟨η, hη, θ, hθd, hθz, -, hθm, hθe⟩ :=
      exists_holomorphic_eqOn_of_accPt_intersection H hH J hJ D' D' hD'o hD'o v v hfec' hfec'
        (fun y hy => hinj y hy.1 hy.2) (fun y hy => hinj y hy.1 hy.2) z q hz' hq'
        (fun n => zs (ψ n)) (fun n => φ (ψ n) (zs (ψ n))) hzψ hψq
        (fun n h => hzO (by
          have h1 : zs (ψ n) = z := congrArg Prod.fst h
          rw [← h1]
          exact ⟨ε _, hε _, φ _, hφD _, hφc _, hφne _, hφm _, hφe _⟩))
        (fun n => (hφe _ _ (mem_ball_self (hε _))).symm)
    obtain ⟨η', hη', hηD⟩ := Metric.isOpen_iff.1 hDo z hz'.1
    have hs1 : ball z (min η η') ⊆ ball z η := ball_subset_ball (min_le_left _ _)
    exact hzO ⟨min η η', lt_min hη hη', θ, (ball_subset_ball (min_le_right _ _)).trans hηD,
      (hθd.continuousOn).mono hs1, by rw [hθz]; exact hqz, fun y hy => hD'D (hθm (hs1 hy)),
      fun y hy => (hθe (hs1 hy)).symm⟩
  have hall : W ⊆ pdO D v := by
    refine hWc.subset_of_closure_inter_subset (pdO_isOpen D v) ?_ hcl
    obtain ⟨y, hy1, hy2⟩ := hWdense _ (pdO_isOpen D v) ⟨x, hx, hxD.1⟩
    exact ⟨y, hy2, hy1⟩
  -- approach the circle
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) :=
    ⟨by simp, fun h => by have := mem_ball_zero_iff.1 (hΓb h); simp at this⟩
  have h1c : (1 : ℂ) ∈ closure W := by
    rw [_root_.mem_closure_iff]
    intro G hG h1G
    refine hWdense G hG ?_
    have : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact h1mem.1
    exact _root_.mem_closure_iff.1 this G hG h1G
  obtain ⟨zs, hzs, hlim⟩ := mem_closure_iff_seq_limit.1 h1c
  choose ε hε φ hφD hφc hφne hφm hφe using fun n => hall (hzs n)
  have hzsD : ∀ n, zs n ∈ D := fun n => hWD (hzs n)
  obtain ⟨ψ, hψ, q, hq, hψq, hvq, hiff⟩ := pd_partner_limit H hH Γ v hv hv0 hΓ hneg hzero zs
    (fun n => φ n (zs n)) hzsD (fun n => hφm n (mem_ball_self (hε n)))
    (fun n => hφe n _ (mem_ball_self (hε n))) 1 h1mem hlim
  have hqs : q ∈ sphere (0 : ℂ) 1 := by
    have h1 : q ∉ ball (0 : ℂ) 1 := fun h => by
      have := mem_ball_zero_iff.1 (hiff.2 h); simp at this
    rw [mem_ball_zero_iff, not_lt] at h1
    exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hq.1) h1)
  have hq1 : q = 1 := hinjb hqs h1s hvq
  rw [hq1] at hψq
  obtain ⟨δ, hδ, hi⟩ := pd_localInj Γ v hv 1 h1mem (himmb 1 h1s)
  obtain ⟨n, h1, h2⟩ := (((hlim.comp hψ.tendsto_atTop).eventually (ball_mem_nhds 1 hδ)).and
    (hψq.eventually (ball_mem_nhds 1 hδ))).exists
  exact hφne (ψ n) (hi ⟨h2, hDcl (hφm _ (mem_ball_self (hε _)))⟩ ⟨h1, hDcl (hzsD _)⟩
    (hφe _ _ (mem_ball_self (hε _))))

/-- A limit of embedded disks with positive `dλ`-energy is embedded. -/
private theorem pd_embedded (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (hed : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (K : Set ℂ) (hK₁ : K ⊆ ball 0 ρ) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hv : IsDiskCurve H J e z₀ K Γ v) (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ K v c)
    (hcinj : Set.InjOn c (Set.Ico 0 1))
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ (Γ : Set ℂ)) v)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hconv : JHolomorphic.TendstoCInftyLocOn u v (ball 0 1 \ (Γ : Set ℂ))) :
    IsEmbeddedOnDisk Γ v := by
  obtain ⟨hneg, hzero, himmb, hinjb⟩ := pd_boundary_embedded H hH J hJ e ρ hed z₀ K hK₁ Γ v hv
    c hc hcinj hΓ
  set D : Set ℂ := ball (0 : ℂ) 1 \ (Γ : Set ℂ) with hD
  have hDo : IsOpen D := pd_isOpen Γ
  have hDcl : D ⊆ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := pd_sub _
  have hfec : IsFiniteEnergyCurve H J D v :=
    ⟨hv.2.1.mono hDcl, fun z hz => hv.2.2.1 z (hDcl hz), hv.2.2.2.1, hv.2.2.2.2.1⟩
  have hDc : IsPreconnected D :=
    (pd_isPathConnected_ball_diff _ Γ.finite_toSet.countable).isConnected.isPreconnected
  have hinj : ∀ z ∈ D, fderiv ℝ v z ≠ 0 → Function.Injective (fderiv ℝ v z) := by
    intro z hz h0
    rw [← pd_fderivWithin_interior v hz.1] at h0 ⊢
    exact pd_diskCurve_inj hH hJ hv (hDcl hz) h0
  -- critical points are isolated
  have hiso : ∀ z ∈ D, ∀ᶠ y in 𝓝[≠] z, y ∈ D → fderiv ℝ v y ≠ 0 := by
    intro z hz
    filter_upwards [eventually_dlambdaDensity_ne_zero_of_isPreconnected H hH J hJ D hDo hDc v hfec.1
      hfec.2.1 hfec.2.2.1 hpos z hz] with y hy hyD h0
    apply hy
    have h1 : HasFDerivAt (fun x => proj H (v x))
        ((fderiv ℝ (proj H) (v y)).comp (fderiv ℝ v y)) y :=
      (((contDiffAt_aCoord_proj H hH (v y) (hfec.2.1 y hyD)).2.differentiableAt
        (by simp)).hasFDerivAt).comp y
        ((hfec.1.contDiffAt (hDo.mem_nhds hyD)).differentiableAt (by simp)).hasFDerivAt
    simp [dlambdaDensity, ds, dt, h1.fderiv, h0, omega0, dot]
  have hN : {z | z ∈ D ∧ fderiv ℝ v z = 0}.Countable := by
    apply pd_countable_of_subsingleton
    intro z hz
    obtain ⟨U, hUo, hzU, hUs⟩ := mem_nhdsWithin.1 (hiso z hz.1)
    refine ⟨U, hUo, hzU, ?_⟩
    have key : ∀ a ∈ {z | z ∈ D ∧ fderiv ℝ v z = 0} ∩ U, a = z := by
      intro a ha
      by_contra hne
      exact hUs ⟨ha.2, hne⟩ ha.1.1 ha.1.2
    intro a ha b hb
    rw [key a ha, key b hb]
  have hO := pd_no_branch H hH J hJ Γ v hv.1 hv.2.1 hv.2.2.1 hfec hΓ hneg hzero himmb hinjb hinj hN
  set D' : Set ℂ := {z | z ∈ D ∧ fderiv ℝ v z ≠ 0} with hD'
  have hD'o : IsOpen D' := (hfec.1.continuousOn_fderiv_of_isOpen hDo (by simp)).isOpen_inter_preimage
    hDo isOpen_ne
  have hD'D : D' ⊆ D := fun z hz => hz.1
  have hfec' : IsFiniteEnergyCurve H J D' v := (isFiniteEnergyCurve_mono H J _ _ v hfec hD'D).1
  have hi' : ∀ y ∈ D', Function.Injective (fderiv ℝ v y) := fun y hy => hinj y hy.1 hy.2
  have hufec : ∀ k, IsFiniteEnergyCurve H J D (u k) := by
    intro k
    have h := (hu k).1
    have h' : IsFiniteEnergyCurve H J (ball 0 1 \ ((∅ : Finset ℂ) : Set ℂ)) (u k) :=
      ⟨h.2.1.mono (pd_sub _), fun z hz => h.2.2.1 z (pd_sub _ hz), h.2.2.2.1, h.2.2.2.2.1⟩
    exact (isFiniteEnergyCurve_mono H J _ D (u k) h' fun z hz => ⟨hz.1, by simp⟩).1
  have hsub0 : ∀ z ∈ D, z ∈ closedBall (0 : ℂ) 1 \ ((∅ : Finset ℂ) : Set ℂ) := fun z hz =>
    ⟨ball_subset_closedBall hz.1, by simp⟩
  have huinj : ∀ k, Set.InjOn (u k) D := fun k => (hu k).2.1.mono hsub0
  have huimm : ∀ k, ∀ z ∈ D, Function.Injective (fderiv ℝ (u k) z) := by
    intro k z hz
    rw [← pd_fderivWithin_interior (u k) hz.1]
    exact (hu k).2.2 z ⟨ball_subset_closedBall hz.1, by simp⟩
  -- injectivity on the noncritical part
  have hinj' : Set.InjOn v D' := by
    intro z hz w hw hzw
    by_contra hne
    have hisol : ∃ ε > 0, ∀ x ∈ ball z ε, ∀ y ∈ ball w ε, v x = v y → x = z ∧ y = w := by
      by_contra hcon
      push Not at hcon
      have hpt : ∀ n : ℕ, ∃ x ∈ ball z (1 / ((n : ℝ) + 1)), ∃ y ∈ ball w (1 / ((n : ℝ) + 1)),
          v x = v y ∧ (x = z → y ≠ w) := fun n => hcon _ (by positivity)
      choose xs hxs ys hys hxy hxne using hpt
      have hlim : ∀ (p : ℂ) (s : ℕ → ℂ), (∀ n : ℕ, s n ∈ ball p (1 / ((n : ℝ) + 1))) →
          Tendsto s atTop (𝓝 p) := by
        intro p s hs
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hs n)).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨η, hη, θ, hθd, hθz, -, hθm, hθe⟩ :=
        exists_holomorphic_eqOn_of_accPt_intersection H hH J hJ D' D' hD'o hD'o v v hfec' hfec'
          hi' hi' z w hz hw xs ys (hlim z xs hxs) (hlim w ys hys)
          (fun n h => hxne n (congrArg Prod.fst h) (congrArg Prod.snd h)) hxy
      obtain ⟨η', hη', hηD⟩ := Metric.isOpen_iff.1 hDo z hz.1
      have hs1 : ball z (min η η') ⊆ ball z η := ball_subset_ball (min_le_left _ _)
      have : z ∈ pdO D v := ⟨min η η', lt_min hη hη', θ,
        (ball_subset_ball (min_le_right _ _)).trans hηD, (hθd.continuousOn).mono hs1,
        by rw [hθz]; exact fun h => hne h.symm, fun y hy => hD'D (hθm (hs1 hy)),
        fun y hy => (hθe (hs1 hy)).symm⟩
      rw [hO] at this; exact this
    have hcv : JHolomorphic.TendstoCInftyLocOn u v D' := fun Q hQ hQc m =>
      hconv Q (hQ.trans hD'D) hQc m
    have huf : ∀ k, IsFiniteEnergyCurve H J D' (u k) := fun k =>
      (isFiniteEnergyCurve_mono H J _ _ (u k) (hufec k) hD'D).1
    obtain ⟨xs, ys, hxs, hys, hev⟩ := exists_intersection_of_tendstoCInftyLocOn H hH J hJ D' D' hD'o
      hD'o v v u u hfec' hfec' hi' hi' huf huf hcv hcv z w hz hw hzw hisol
    have h1 : ∀ᶠ k in atTop, xs k = ys k := by
      filter_upwards [hev, hxs.eventually (hD'o.mem_nhds hz), hys.eventually (hD'o.mem_nhds hw)]
        with k h1 h2 h3
      exact huinj k (hD'D h2) (hD'D h3) h1
    exact hne (tendsto_nhds_unique hxs (hys.congr' (h1.mono fun k h => h.symm)))
  -- there are no critical points
  have hnocrit : ∀ p ∈ D, fderiv ℝ v p ≠ 0 := by
    intro p hp h0
    obtain ⟨r₁, hr₁, hr₁D⟩ := Metric.isOpen_iff.1 hDo p hp
    obtain ⟨r₂, hr₂, hr₂N⟩ := Metric.mem_nhdsWithin_iff.1 (hiso p hp)
    have hin : ∀ y ∈ ball p (min r₁ r₂), y ≠ p → y ∈ D' := fun y hy hne =>
      ⟨hr₁D (ball_subset_ball (min_le_left _ _) hy),
        hr₂N ⟨ball_subset_ball (min_le_right _ _) hy, hne⟩
          (hr₁D (ball_subset_ball (min_le_left _ _) hy))⟩
    obtain ⟨r, hr, hrr, hrne⟩ : ∃ r > 0, r ≤ min r₁ r₂ ∧ ∀ y ∈ ball p r, v y = v p → y = p := by
      by_cases hex : ∃ y ∈ ball p (min r₁ r₂), y ≠ p ∧ v y = v p
      · obtain ⟨y, hy, hyp, hvy⟩ := hex
        have hd : 0 < dist y p := dist_pos.2 hyp
        refine ⟨dist y p, hd, (mem_ball.1 hy).le, fun x hx hvx => ?_⟩
        by_contra hxp
        have h1 := hinj' (hin x (ball_subset_ball (mem_ball.1 hy).le hx) hxp) (hin y hy hyp)
          (hvx.trans hvy.symm)
        rw [h1] at hx
        exact lt_irrefl _ (mem_ball.1 hx)
      · push Not at hex
        exact ⟨min r₁ r₂, lt_min hr₁ hr₂, le_rfl, fun y hy hvy => by
          by_contra hne
          exact hex y hy hne hvy⟩
    have hrD : ball p r ⊆ D := (ball_subset_ball (hrr.trans (min_le_left _ _))).trans hr₁D
    have hvinj : Set.InjOn v (ball p r) := by
      intro x hx y hy hxy
      by_cases hxp : x = p
      · rw [hxp] at hxy ⊢
        exact (hrne y hy hxy.symm).symm
      · by_cases hyp : y = p
        · rw [hyp] at hxy
          exact absurd (hrne x hx hxy) hxp
        · exact hinj' (hin x (ball_subset_ball hrr hx) hxp) (hin y (ball_subset_ball hrr hy) hyp) hxy
    obtain ⟨hJac, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
    have hres := JHolomorphic.injective_fderiv_of_tendstoCInftyLocOn_of_injOn
      (by simp : Module.finrank ℝ (V 1) = 4) (Jtilde H J) {y | y ≠ 0} hJac p r hr u v
      (fun k => ⟨(hufec k).1.mono hrD, fun y hy => (hufec k).2.1 y (hrD hy),
        fun y hy => (hufec k).2.2.1 y (hrD hy)⟩)
      (fun k => (huinj k).mono hrD) (fun k y hy => huimm k y (hrD hy))
      ⟨hfec.1.mono hrD, fun y hy => hfec.2.1 y (hrD hy), fun y hy => hfec.2.2.1 y (hrD hy)⟩
      (fun Q hQ hQc m => hconv Q (hQ.trans hrD) hQc m) hvinj
    rw [h0] at hres
    exact one_ne_zero (hres (show (0 : ℂ →L[ℝ] V 1) 1 = (0 : ℂ →L[ℝ] V 1) 0 by simp))
  have hcases : ∀ x ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), x ∈ D' ∨ x ∈ sphere (0 : ℂ) 1 := by
    intro x hx
    by_cases hxb : x ∈ ball (0 : ℂ) 1
    · exact Or.inl ⟨⟨hxb, hx.2⟩, hnocrit x ⟨hxb, hx.2⟩⟩
    · rw [mem_ball_zero_iff, not_lt] at hxb
      exact Or.inr (mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx.1) hxb))
  constructor
  · intro x hx y hy hxy
    rcases hcases x hx with h1 | h1 <;> rcases hcases y hy with h2 | h2
    · exact hinj' h1 h2 hxy
    · have h3 := hneg x h1.1
      rw [hxy, hzero y h2] at h3; exact absurd h3 (lt_irrefl _)
    · have h3 := hneg y h2.1
      rw [← hxy, hzero x h1] at h3; exact absurd h3 (lt_irrefl _)
    · exact hinjb h1 h2 hxy
  · intro x hx
    rcases hcases x hx with h1 | h1
    · rw [pd_fderivWithin_interior v h1.1.1]; exact hi' x h1
    · exact himmb x h1

end FiniteEnergyPlane

open FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem crs_embedded (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (K : Set ℂ) (hKρ : K ⊆ ball 0 ρ)
    (u : ℕ → ℂ → V 1) (hu : ∀ ν, IsEmbeddedHoloDisk H J e z₀ K (u ν))
    (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ K ∅ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) ∅)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ K v c) (hinj : Set.InjOn c (Set.Ico 0 1)) :
    IsEmbeddedHoloDisk H J e z₀ K v := by
  refine ⟨hv, pd_embedded H hH J hJ e ρ he z₀ K hKρ ∅ v hv c hc hinj (by simp) ?_ u hu ?_⟩
  · have := (aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ he z₀ K hKρ ∅ v hv
      (by simp)).2.2 rfl
    simpa using this
  · have := pd_interior hconv
    simpa using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (K : Set ℂ) (hKρ : K ⊆ ball 0 ρ)
    (u : ℕ → ℂ → V 1) (hu : ∀ ν, IsEmbeddedHoloDisk H J e z₀ K (u ν))
    (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ K ∅ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) ∅)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ K v c) (hinj : Set.InjOn c (Set.Ico 0 1)) :
    IsEmbeddedHoloDisk H J e z₀ K v :=
  crs_embedded H hH J hJ e ρ he z₀ K hKρ u hu v hv hconv c hc hinj

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `u ν` be embedded `J̃`-holomorphic disks with boundary on the embedded disk `e`, converging in `C^∞` on the closed unit
disk to a `J̃`-holomorphic disk `v` with boundary on `e`. If the boundary loop of `v` is injective on a period, then `v` is embedded. -/
theorem isEmbeddedHoloDisk_of_tendstoCInftyLocWithin (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (K : Set ℂ) (hKρ : K ⊆ ball 0 ρ)
    (u : ℕ → ℂ → V 1) (hu : ∀ ν, IsEmbeddedHoloDisk H J e z₀ K (u ν))
    (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ K ∅ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) ∅)
    (c : ℝ → ℂ) (hc : HasDiskBoundary e z₀ K v c) (hinj : Set.InjOn c (Set.Ico 0 1)) :
    IsEmbeddedHoloDisk H J e z₀ K v := by
  first
  | exact _root_.solution H hH J hJ e ρ he z₀ K hKρ u hu v hv hconv c hc hinj
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
