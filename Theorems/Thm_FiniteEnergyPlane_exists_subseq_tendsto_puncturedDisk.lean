import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk
import Theorems.Thm_FiniteEnergyPlane_exists_gradNorm_le_near_boundary
import Theorems.Thm_FiniteEnergyPlane_norm_sub_le_of_norm_fderiv_le_interior
import Theorems.Thm_FiniteEnergyPlane_isCompact_aCoord_slab
import Theorems.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
import Theorems.Thm_FiniteEnergyPlane_lintegral_energyDensity_le_liminf
import Theorems.Thm_FiniteEnergyPlane_energy_le_diskArea
import Theorems.Thm_FiniteEnergyPlane_tendsto_of_tendsto_comp_of_injOn_isCompact
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_punctured_disk_asymptotics
import Theorems.Thm_FiniteEnergyPlane_isAsymptoticallyCylindricalEnd_of_isNondegenerate
import Theorems.Thm_FiniteEnergyPlane_exists_expDecay_of_isAsymptoticallyCylindricalEnd
import Theorems.Thm_FiniteEnergyPlane_tendsto_loopAction_of_isRemovablePuncture
import Theorems.Thm_FiniteEnergyPlane_loopAction_le_and_dlambdaEnergy_annulus_eq
import Theorems.Thm_FiniteEnergyPlane_tendsto_loopAction_of_tendstoCInftyLocOn
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_comp_affine
import Theorems.Thm_FiniteEnergyPlane_loopAction_cwLoop_eq_neg_ccwLoop
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_mono
import Theorems.Thm_FiniteEnergyPlane_exists_intersection_of_tendstoCInftyLocOn
import Theorems.Thm_FiniteEnergyPlane_exists_holomorphic_eqOn_of_accPt_intersection
import Theorems.Thm_FiniteEnergyPlane_aCoord_neg_and_boundary_pos_of_isDiskCurve
import Theorems.Thm_FiniteEnergyPlane_contDiff_and_transverse_boundary_of_isDiskCurve
import Theorems.Thm_FiniteEnergyPlane_exists_leafExitMap
import Theorems.Thm_FiniteEnergyPlane_eventually_dlambdaDensity_ne_zero_of_isPreconnected
import Theorems.Thm_FiniteEnergyPlane_fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
import Theorems.Thm_FiniteEnergyPlane_tendsto_aCoord_atBot_of_isNondegenerateEnd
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

/-- Uniform gradient bounds together with the boundary condition `a = 0` confine a sequence of maps,
on each compact set, to a compact subset of `V 1 \ {0}`. -/
private theorem pd_image_compact (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (Γ : Finset ℂ)
    (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1)) (hu0 : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, u k z ≠ 0)
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (u k z) = 0)
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 \ (Γ : Set ℂ) →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M)
    (Q : Set ℂ) (hQ : IsCompact Q) (hQΓ : Q ⊆ closedBall 0 1 \ (Γ : Set ℂ)) :
    ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K' := by
  set a : ℕ → ℂ → ℝ := fun k z => aCoord H (u k z) with ha
  have hac : ∀ k, ContDiffOn ℝ ∞ (a k) (closedBall 0 1) := fun k z hz =>
    (contDiffAt_aCoord_proj H hH (u k z) (hu0 k z hz)).1.comp_contDiffWithinAt z (hu k z hz)
  -- local Lipschitz bounds
  have hloc : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ r > 0, ball z r ⊆ (Γ : Set ℂ)ᶜ ∧ ∃ L : ℝ,
      ∀ k, ∀ x ∈ ball z r ∩ closedBall 0 1, ∀ y ∈ ball z r ∩ closedBall 0 1,
        |a k x - a k y| ≤ L := by
    intro z hz
    obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (Γ.finite_toSet.isClosed.isOpen_compl.mem_nhds (show z ∈ (Γ : Set ℂ)ᶜ from hz.2))
    set s : Set ℂ := closedBall z r ∩ closedBall 0 1 with hs
    have hsQ : IsCompact s := (isCompact_closedBall z r).inter_right isClosed_closedBall
    obtain ⟨M, hM⟩ := hgrad s hsQ fun x hx => ⟨hx.2, hrb hx.1⟩
    have hsi : interior s = ball z r ∩ ball 0 1 := by
      rw [hs, interior_inter, interior_closedBall _ hr.ne', interior_closedBall _ one_ne_zero]
    have hne : (interior s).Nonempty := by
      rw [hsi]
      have hzc : z ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; exact hz.1
      exact (_root_.mem_closure_iff.1 hzc) (ball z r) isOpen_ball (mem_ball_self hr)
    refine ⟨r, hr, ball_subset_closedBall.trans hrb, |M| * (2 * r), fun k x hx y hy => ?_⟩
    have := norm_sub_le_of_norm_fderiv_le_interior (a k) s
      ((convex_closedBall z r).inter (convex_closedBall 0 1)) hne
      ((hac k).continuousOn.mono Set.inter_subset_right) |M| (fun w hw => by
        rw [hsi] at hw
        refine ⟨((hac k).contDiffAt (closedBall_mem_nhds_of_mem hw.2)).differentiableAt (by simp), ?_⟩
        have h1 := hM k w ⟨⟨ball_subset_closedBall hw.1, ball_subset_closedBall hw.2⟩, hw.2⟩
        have h2 : ‖fderiv ℝ (a k) w‖ ≤ gradNorm H (u k) w :=
          le_add_of_nonneg_right (norm_nonneg _)
        exact (h2.trans h1).trans (le_abs_self M))
      x ⟨ball_subset_closedBall hx.1, hx.2⟩ y ⟨ball_subset_closedBall hy.1, hy.2⟩
    rw [Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg M))
    have h1 := mem_ball_iff_norm.1 hx.1
    have h2 := mem_ball_iff_norm.1 hy.1
    calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; ring
      _ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  -- pointwise bounds propagate
  set A : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ) ∧ ∃ M, ∀ k, |a k z| ≤ M} with hA
  have hprop : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ r > 0, ball z r ⊆ (Γ : Set ℂ)ᶜ ∧
      ∀ x ∈ ball z r ∩ closedBall 0 1, (∃ M, ∀ k, |a k x| ≤ M) →
        ∃ M, ∀ k, ∀ y ∈ ball z r ∩ closedBall 0 1, |a k y| ≤ M := by
    intro z hz
    obtain ⟨r, hr, hrb, L, hL⟩ := hloc z hz
    refine ⟨r, hr, hrb, fun x hx ⟨M, hM⟩ => ⟨M + L, fun k y hy => ?_⟩⟩
    have h1 := hL k y hy x hx
    have h2 := hM k
    calc |a k y| = |a k x + (a k y - a k x)| := by congr 1; ring
      _ ≤ |a k x| + |a k y - a k x| := abs_add_le _ _
      _ ≤ M + L := add_le_add h2 h1
  have hpc : IsPreconnected (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
    (pd_isPathConnected_ball_diff _ Γ.finite_toSet.countable).isConnected.isPreconnected
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz, hzM⟩
    obtain ⟨r, hr, hrb, h⟩ := hprop z (pd_sub _ hz)
    obtain ⟨M, hM⟩ := h z ⟨mem_ball_self hr, ball_subset_closedBall hz.1⟩ hzM
    obtain ⟨r', hr', hrb'⟩ := Metric.isOpen_iff.1 (pd_isOpen Γ) z hz
    refine ⟨min r r', lt_min hr hr', fun y hy => ⟨hrb' (ball_subset_ball (min_le_right _ _) hy), M,
      fun k => hM k y ⟨ball_subset_ball (min_le_left _ _) hy, ?_⟩⟩⟩
    exact ball_subset_closedBall (hrb' (ball_subset_ball (min_le_right _ _) hy)).1
  have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) :=
    ⟨by simp, fun h => by have := mem_ball_zero_iff.1 (hΓ h); simp at this⟩
  have hAne : ((ball (0 : ℂ) 1 \ (Γ : Set ℂ)) ∩ A).Nonempty := by
    obtain ⟨r, hr, hrb, h⟩ := hprop 1 h1mem
    obtain ⟨M, hM⟩ := h 1 ⟨mem_ball_self hr, h1mem.1⟩ ⟨0, fun k => by
      have : a k 1 = 0 := hb k 1 (by simp)
      rw [this, abs_zero]⟩
    have hzc : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact h1mem.1
    obtain ⟨y, hy1, hy2⟩ := (_root_.mem_closure_iff.1 hzc) (ball 1 r) isOpen_ball (mem_ball_self hr)
    exact ⟨y, ⟨hy2, hrb hy1⟩, ⟨hy2, hrb hy1⟩, M, fun k => hM k y ⟨hy1, ball_subset_closedBall hy2⟩⟩
  have hAcl : closure A ∩ (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) ⊆ A := by
    rintro z ⟨hzc, hz⟩
    obtain ⟨r, hr, hrb, h⟩ := hprop z (pd_sub _ hz)
    obtain ⟨y, hy1, hy2⟩ := (_root_.mem_closure_iff.1 hzc) (ball z r) isOpen_ball (mem_ball_self hr)
    obtain ⟨M, hM⟩ := h y ⟨hy1, ball_subset_closedBall hy2.1.1⟩ hy2.2
    exact ⟨hz, M, fun k => hM k z ⟨mem_ball_self hr, ball_subset_closedBall hz.1⟩⟩
  have hall : ball (0 : ℂ) 1 \ (Γ : Set ℂ) ⊆ A :=
    hpc.subset_of_closure_inter_subset hAo hAne hAcl
  have hpt : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), ∃ M, ∀ k, |a k z| ≤ M := by
    intro z hz
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · exact (hall ⟨hzb, hz.2⟩).2
    · refine ⟨0, fun k => ?_⟩
      have h1 : z ∈ sphere (0 : ℂ) 1 := by
        have h2 := mem_closedBall_zero_iff.1 hz.1
        rw [mem_ball_zero_iff, not_lt] at hzb
        rw [mem_sphere_zero_iff_norm]; linarith
      have : a k z = 0 := hb k z h1
      rw [this, abs_zero]
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, ∀ z ∈ Q, |a k z| ≤ M := by
    refine hQ.induction_on (p := fun s => ∃ M, ∀ k, ∀ z ∈ s, |a k z| ≤ M) ⟨0, by simp⟩
      (fun s t hst ⟨M, hM⟩ => ⟨M, fun k z hz => hM k z (hst hz)⟩)
      (fun s t ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun k z hz => hz.elim
        (fun h => (hM k z h).trans (le_max_left _ _))
        (fun h => (hM' k z h).trans (le_max_right _ _))⟩) ?_
    intro z hz
    obtain ⟨r, hr, hrb, h⟩ := hprop z (hQΓ hz)
    obtain ⟨M, hM⟩ := h z ⟨mem_ball_self hr, (hQΓ hz).1⟩ (hpt z (hQΓ hz))
    exact ⟨ball z r ∩ Q, by rw [Set.inter_comm]; exact inter_mem_nhdsWithin Q (ball_mem_nhds z hr), M, fun k y hy =>
      hM k y ⟨hy.1, (hQΓ hy.2).1⟩⟩
  exact ⟨{y | y ≠ 0 ∧ |aCoord H y| ≤ M}, isCompact_aCoord_slab H hH J hJ M, fun h => h.1 rfl,
    fun k z hz => ⟨hu0 k z (hQΓ hz).1, hM k z hz⟩⟩

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma pd_diskCurve_mono {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ}
    {A B : Set ℂ} (hAB : A ⊆ B) {Γ : Finset ℂ} {u : ℂ → V 1} (h : IsDiskCurve H J e z₀ A Γ u) :
    IsDiskCurve H J e z₀ B Γ u := by
  obtain ⟨h1, h2, h3, h4, h5, c, hc, hw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, c, fun t => ⟨hAB (hc t).1, (hc t).2⟩, hw⟩

private lemma pd_clm {α X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {l : Filter α} {f : α → X →L[ℝ] Y} {g : α → X} {F : X →L[ℝ] Y} {G : X}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
    Tendsto (fun a => f a (g a)) l (𝓝 (F G)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := Y)).continuous.tendsto (F, G)).comp
    (hf.prodMk_nhds hg)

/-- Extraction of a limit map off finitely many interior points. -/
private theorem pd_limit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hc : ∀ n, HasDiskBoundary e z₀ K (u n) (c n))
    (hl : ∀ n, SameLeaf e (c n 0) q₁ ∧ SameLeaf e (c n (1 / 4)) q₂ ∧ SameLeaf e (c n (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ (Γ : Finset ℂ) (v : ℂ → V 1),
      (Γ : Set ℂ) ⊆ ball 0 1 ∧ ContDiffOn ℝ ∞ v (closedBall 0 1 \ (Γ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), v z ≠ 0) ∧
      TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) Γ ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u (φ j)) := by
  classical
  obtain ⟨φ₁, hφ₁, γ, hγ, Γ₀, -, hgr₀, hen⟩ :=
    exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk H hH J hJ P e z₀ he K hK hK₁ hK₀
      q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc (fun k => (hl k).1) (fun k => (hl k).2.1)
      (fun k => (hl k).2.2)
  obtain ⟨ε, hε, M₂, hM₂⟩ := exists_gradNorm_le_near_boundary H hH J hJ P e z₀ he K hK hK₁ hK₀
      q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃
  set Γ : Finset ℂ := Γ₀.filter (fun z => z ∈ ball (0 : ℂ) 1) with hΓdef
  have hΓb : (Γ : Set ℂ) ⊆ ball 0 1 := fun z hz => (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
  obtain ⟨ρ, hed, hz₀b, hchar, -⟩ := he.1
  have hDρ : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hed.2.1
  set f : ℕ → ℂ → V 1 := fun k => u (φ₁ k) with hf
  have hfs : ∀ k, ContDiffOn ℝ ∞ (f k) (closedBall 0 1) := fun k => by
    simpa using (hu (φ₁ k)).1.2.1
  have hf0 : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, f k z ≠ 0 := fun k z hz =>
    (hu (φ₁ k)).1.2.2.1 z ⟨hz, by simp⟩
  have hfb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, f k z ∈ e '' K := by
    intro k z hz
    have h1 := (hc (φ₁ k)).1 (Complex.arg z / (2 * π))
    rw [pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)] at h1
    exact ⟨_, h1.1, h1.2.symm⟩
  have hfa : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, aCoord H (f k z) = 0 := by
    intro k z hz
    obtain ⟨x, hx, hxe⟩ := hfb k z hz
    rw [← hxe]
    exact aCoord_eq_zero_of_mem_energySurface H hH _ (hed.2.2.1 (hDρ (hK₁ hx)))
  have hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 \ (Γ : Set ℂ) →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (f k) z ≤ M := by
    intro Q hQ hQΓ
    obtain ⟨M, hM⟩ := hgr₀ (Q ∩ closedBall 0 (1 - ε)) (hQ.inter_right isClosed_closedBall) (by
      rintro z ⟨hzQ, hz⟩
      refine ⟨(hQΓ hzQ).1, fun hzΓ => (hQΓ hzQ).2 ?_⟩
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hzΓ, ?_⟩)
      rw [mem_ball_zero_iff]
      have := mem_closedBall_zero_iff.1 hz
      linarith)
    refine ⟨max M M₂, fun k z hz => ?_⟩
    by_cases h : 1 - ε < ‖z‖
    · exact (hM₂ _ _ (hu (φ₁ k)) (hc (φ₁ k)) (hl _).1 (hl _).2.1 (hl _).2.2 z h
        (mem_ball_zero_iff.1 hz.2)).trans (le_max_right _ _)
    · exact (hM k z ⟨⟨hz.1, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩, hz.2⟩).trans (le_max_left _ _)
  have himg := pd_image_compact H hH J hJ Γ hΓb f hfs hf0 hfa hgrad
  have hUo : IsOpen ((Γ : Set ℂ)ᶜ) := Γ.finite_toSet.isClosed.isOpen_compl
  have hbd := exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le H hH J hJ e ρ hed K hK
    (hK₁.trans hDρ) (fun z hz h0 => hK₀ (by
      rw [← (hchar z (hDρ (hK₁ hz))).1 h0]; exact hz)) (Γ : Set ℂ)ᶜ hUo f
    (fun k => (hfs k).mono Set.inter_subset_left)
    (fun k z hz => (hu (φ₁ k)).1.2.2.2.1 z ⟨hz.1, by simp⟩)
    (fun k z hz => hfb k z hz.1) himg hgrad
  obtain ⟨φ₂, hφ₂, v, hv, hconv⟩ :=
    exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open (convex_closedBall (0 : ℂ) 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) (Γ : Set ℂ)ᶜ hUo f
      (fun k => (hfs k).mono Set.inter_subset_left) (fun Q hQ hQc => hbd Q hQc hQ)
  have hconv' : TendstoCInftyLocWithin (fun n => u (φ₁ (φ₂ n))) v (closedBall 0 1) Γ :=
    fun Q hQ hQc m => hconv Q hQ hQc m
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, γ, hγ, Γ, v, hΓb, hv, ?_, hconv', ?_⟩
  · intro z hz h0
    obtain ⟨K', hK', hK'0, hin⟩ := himg {z} isCompact_singleton (Set.singleton_subset_iff.2 hz)
    refine hK'0 ?_
    rw [← h0]
    exact hK'.isClosed.mem_of_tendsto (pd_pointwise hconv' hz)
      (Eventually.of_forall fun k => hin _ z rfl)
  · intro z hz δ hδ
    exact hφ₂.tendsto_atTop.eventually (hen z (Finset.mem_filter.1 hz).1 δ hδ)

/-- The boundary loops converge, uniformly, to a boundary loop of the limit. -/
private theorem pd_boundary (H : V 1 → ℝ) (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ)
    (hc : ∀ n, HasDiskBoundary e z₀ K (u n) (c n)) (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ (Γ : Set ℂ)))
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ) :
    ∃ c' : ℝ → ℂ, HasDiskBoundary e z₀ K v c' := by
  obtain ⟨ρ, hed, -⟩ := he.1
  have hKρ : K ⊆ ball 0 ρ := hK₁.trans (closedBall_subset_ball hed.2.1)
  have hinj : Set.InjOn e K := hed.2.2.2.1.mono hKρ
  have hec : Continuous e := hed.1.continuous
  have hcl : IsClosed (e '' K) := (hK.image hec).isClosed
  have hpt : ∀ t, Tendsto (fun n => u n (ccwLoop 1 t)) atTop (𝓝 (v (ccwLoop 1 t))) := fun t =>
    pd_pointwise hconv (pd_loop_mem hΓ t)
  have hmem : ∀ t, ∃ x ∈ K, e x = v (ccwLoop 1 t) := fun t =>
    hcl.mem_of_tendsto (hpt t) (Eventually.of_forall fun n =>
      ⟨c n t, ((hc n).1 t).1, ((hc n).1 t).2.symm⟩)
  choose c' hc'K hc'e using hmem
  have hvl : Continuous fun t => v (ccwLoop 1 t) :=
    (hv.comp_contDiff pd_loop_contDiff (pd_loop_mem hΓ)).continuous
  have hc'c : Continuous c' := by
    rw [continuous_iff_continuousAt]
    intro t
    refine tendsto_of_tendsto_comp_of_injOn_isCompact hK hec.continuousOn hinj hc'K (hc'K t) ?_
    simp only [hc'e]
    exact hvl.tendsto t
  have hper : Function.Periodic c' 1 := fun t =>
    hinj (hc'K _) (hc'K _) (by rw [hc'e, hc'e, pd_loop_periodic t])
  refine ⟨c', fun t => ⟨hc'K t, (hc'e t).symm⟩, ?_⟩
  -- uniform closeness
  have hKne : K.Nonempty := ⟨_, hc'K 0⟩
  set d : ℝ := infDist z₀ K with hd
  have hdpos : 0 < d := (hK.isClosed.notMem_iff_infDist_pos hKne).1 hK₀
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist (e x) (e y) < δ → dist x y < d := by
    set T : Set (ℂ × ℂ) := (K ×ˢ K) ∩ {p | d ≤ dist p.1 p.2} with hT
    have hTc : IsCompact T := (hK.prod hK).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    rcases T.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
      by_contra hcon
      have : (x, y) ∈ T := ⟨⟨hx, hy⟩, not_lt.1 hcon⟩
      rw [h] at this; exact this
    · obtain ⟨p, hp, hmin⟩ := hTc.exists_isMinOn h
        ((hec.comp continuous_fst).dist (hec.comp continuous_snd)).continuousOn
      refine ⟨dist (e p.1) (e p.2), dist_pos.2 fun heq => ?_, fun x hx y hy hxy => ?_⟩
      · have h1 := hinj hp.1.1 hp.1.2 heq
        have h2 : d ≤ dist p.1 p.2 := hp.2
        rw [h1, dist_self] at h2; linarith
      · by_contra hcon
        exact absurd (hmin (show (x, y) ∈ T from ⟨⟨hx, hy⟩, not_lt.1 hcon⟩)) (not_le.2 hxy)
  have hsph : TendstoUniformlyOn u v atTop (sphere (0 : ℂ) 1) := by
    refine pd_unif hconv (fun z hz => ⟨sphere_subset_closedBall hz, fun h => ?_⟩)
      (isCompact_sphere 0 1)
    have := mem_ball_zero_iff.1 (hΓ h)
    rw [mem_sphere_zero_iff_norm.1 hz] at this; exact lt_irrefl _ this
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hsph δ hδ).exists
  refine hasLoopWind_of_re_conj_mul_pos (hc n).2 (hc'c.sub continuous_const)
    (fun t => by simp only [hper t]) fun t => ?_
  have h1 : dist (c n t) (c' t) < d := by
    refine hδK _ ((hc n).1 t).1 _ (hc'K t) ?_
    rw [hc'e, ← ((hc n).1 t).2, dist_comm]
    exact hn _ (mem_sphere_zero_iff_norm.2 (pd_loop_norm t))
  have h2 : d ≤ ‖c n t - z₀‖ := by
    rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem ((hc n).1 t).1
  set x := c n t - z₀ with hx
  set y := c' t - z₀ with hy
  have h3 : ‖x - y‖ < ‖x‖ := by
    have : x - y = c n t - c' t := by rw [hx, hy]; ring
    rw [this, ← dist_eq_norm]; linarith
  have h4 : ‖x - y‖ ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h4
  simp only [Complex.sub_re, Complex.sub_im] at h4
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg y.re, mul_self_nonneg y.im]

/-- The Hofer energy of an embedded disk is at most the disk area. -/
private theorem pd_energy_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK₁ : K ⊆ closedBall 0 1) (u : ℂ → V 1) (hu : IsEmbeddedHoloDisk H J e z₀ K u) :
    energy H (ball 0 1) u ≤ diskArea e := by
  have := energy_le_diskArea H hH J hJ P e z₀ he ∅ u (pd_diskCurve_mono hK₁ hu.1) (by simp)
  simpa using this

/-- The limit is a punctured disk curve with energy at most the disk area. -/
private theorem pd_limit_isDiskCurve (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀) (hfin : diskArea e < ⊤)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hc : ∀ n, HasDiskBoundary e z₀ K (u n) (c n)) (Γ : Finset ℂ) (hΓ : (Γ : Set ℂ) ⊆ ball 0 1)
    (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ (Γ : Set ℂ)))
    (hv0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), v z ≠ 0)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ) :
    IsDiskCurve H J e z₀ K Γ v := by
  have hint := pd_interior hconv
  have hWo := pd_isOpen Γ
  obtain ⟨⟨-, hJc, -⟩, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hus : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1) := fun k => by simpa using (hu k).1.2.1
  have hu0 : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, u k z ≠ 0 := fun k z hz =>
    (hu k).1.2.2.1 z ⟨hz, by simp⟩
  refine ⟨hΓ, hv, hv0, ?_, ?_, pd_boundary H P e z₀ he K hK hK₁ hK₀ u c hc Γ hΓ v hv hconv⟩
  · intro z hz
    refine ⟨((hv.mono (pd_sub _)).contDiffAt (hWo.mem_nhds hz)).differentiableAt (by simp), ?_⟩
    obtain ⟨h0, h1⟩ := pd_conv_pointwise hint hz
    have hJz : ContinuousAt (Jtilde H J) (v z) :=
      hJc.continuousOn.continuousAt (isOpen_ne.mem_nhds (hv0 z (pd_sub _ hz)))
    have h2 : Tendsto (fun k => JHolomorphic.dbarJ (Jtilde H J) (u k) z) atTop
        (𝓝 (JHolomorphic.dbarJ (Jtilde H J) v z)) :=
      (pd_clm h1 tendsto_const_nhds).add
        (pd_clm (hJz.tendsto.comp h0) (pd_clm h1 tendsto_const_nhds))
    have h3 : ∀ k, JHolomorphic.dbarJ (Jtilde H J) (u k) z = 0 := fun k =>
      ((hu k).1.2.2.2.1 z ⟨hz.1, by simp⟩).2
    simp only [h3] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · refine lt_of_le_of_lt (iSup₂_le fun ψ hψ => ?_) hfin
    refine (lintegral_energyDensity_le_liminf H hH J hJ _ hWo u v
      (Eventually.of_forall fun k => ⟨((hus k).mono
        (Set.diff_subset.trans ball_subset_closedBall)).of_le (by simp),
        fun z hz => hu0 k z (ball_subset_closedBall hz.1)⟩)
      ((hv.mono (pd_sub _)).of_le (by simp)) (fun z hz => hv0 z (pd_sub _ hz))
      (fun z hz => pd_conv_pointwise hint hz) ψ (hψ.1.of_le (by simp))).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall fun k => ?_)).trans_eq
      (liminf_const (f := (atTop : Filter ℕ)) (diskArea e))
    refine le_trans (lintegral_mono_set Set.diff_subset) (le_trans ?_
      (pd_energy_le H hH J hJ P e z₀ he K hK₁ (u k) (hu k)))
    exact le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (energyDensity H φ (u k) z)) ψ hψ

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem pd_dlambda_le_energy (H : V 1 → ℝ) (u : ℂ → V 1) (A : Set ℂ) :
    dlambdaEnergy H A u ≤ energy H A u := by
  have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  refine le_trans (le_of_eq ?_)
    (le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
      ∫⁻ z in A, ENNReal.ofReal (energyDensity H φ u z)) _ hadm)
  simp [dlambdaEnergy, energyDensity, dlambdaDensity]

private lemma pd_circle_mem {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 \ {0} := by
  have hn : ‖circleMap 0 ρ θ‖ = ρ := by simp [circleMap, abs_of_pos hρ.1]
  refine ⟨by simp [mem_ball, hn, hρ.2], ?_⟩
  intro h0
  have h0' : circleMap 0 ρ θ = 0 := h0
  rw [h0', norm_zero] at hn
  exact hρ.1.ne hn

private lemma pd_cw_ccw (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : ℂ → V 1)
    (hU : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) U) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    loopAction H U (cwLoop 0 ρ) = -loopAction H U (ccwLoop ρ) := by
  obtain ⟨-, hprojs, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  exact loopAction_cwLoop_eq_neg_ccwLoop H U (isOpen_ball.sdiff isClosed_singleton)
    (hprojs.comp hU.1 (fun z hz => hU.2.1 z hz)) ρ (pd_circle_mem hρ)

/-- On a disk without puncture, the action of a circle controls, and is controlled by, energy. -/
private theorem pd_action_bounds (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (U : ℂ → V 1)
    (hU : IsFiniteEnergyCurve H J (ball 0 1) U) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    dlambdaEnergy H (ball 0 ρ) U ≤ ENNReal.ofReal (loopAction H U (ccwLoop ρ)) ∧
      loopAction H U (ccwLoop ρ) ≤ (energy H (ball 0 1) U).toReal := by
  have hU' : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) U :=
    (isFiniteEnergyCurve_mono H J _ _ U hU Set.diff_subset).1
  set A : ℝ → ℝ := fun ρ => loopAction H U (ccwLoop ρ) with hA
  have hA0 : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_loopAction_of_isRemovablePuncture H hH J hJ U
      ⟨U, hU.1, hU.2.1, hU.2.2.1, fun _ _ _ => rfl⟩
    have h2 := h1.neg
    rw [neg_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
    rw [pd_cw_ccw H hH J hJ U hU' hr, neg_neg]
  have hann : ∀ a ∈ Set.Ioc 0 ρ, A a ≤ A ρ ∧
      dlambdaEnergy H (ball 0 ρ \ ball 0 a) U = ENNReal.ofReal (A ρ - A a) := fun a ha =>
    loopAction_le_and_dlambdaEnergy_annulus_eq H hH J hJ (ball 0 1) isOpen_ball U hU a ρ ha.1 ha.2
      (fun z _ hz => mem_ball_zero_iff.2 (hz.trans_lt hρ.2))
  have hmon : ∀ a ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ A a := by
    intro a ha
    refine le_of_tendsto hA0 ?_
    filter_upwards [Ioc_mem_nhdsGT ha.1] with b hb
    exact (loopAction_le_and_dlambdaEnergy_annulus_eq H hH J hJ (ball 0 1) isOpen_ball U hU b a hb.1
      hb.2 (fun z _ hz => mem_ball_zero_iff.2 (hz.trans_lt ha.2))).1
  constructor
  · set s : ℕ → Set ℂ := fun k => ball 0 ρ \ ball 0 (ρ / (k + 1)) with hs
    have hk : ∀ k : ℕ, ρ / (k + 1) ∈ Set.Ioc 0 ρ := fun k => by
      have : (0 : ℝ) < k + 1 := by positivity
      refine ⟨div_pos hρ.1 this, div_le_self hρ.1.le (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hsm : Monotone s := by
      intro i j hij
      refine Set.diff_subset_diff_right (ball_subset_ball ?_)
      exact div_le_div_of_nonneg_left hρ.1.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    have hun : ⋃ k, s k = ball (0 : ℂ) ρ \ {0} := by
      ext z
      simp only [hs, Set.mem_iUnion, Set.mem_diff, Set.mem_singleton_iff, mem_ball_zero_iff, not_lt]
      constructor
      · rintro ⟨k, h1, h2⟩
        exact ⟨h1, fun h0 => by rw [h0, norm_zero] at h2; exact absurd h2 (not_le.2 (hk k).1)⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk'⟩ := exists_nat_gt (ρ / ‖z‖)
        refine ⟨k, h1, ?_⟩
        have hz := norm_pos_iff.2 h2
        rw [div_lt_iff₀ hz] at hk'
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    have hae : dlambdaEnergy H (ball 0 ρ) U = dlambdaEnergy H (ball 0 ρ \ {0}) U := by
      refine (setLIntegral_congr ?_).symm
      exact diff_null_ae_eq_self (measure_singleton _)
    rw [hae, ← hun]
    unfold dlambdaEnergy
    rw [setLIntegral_iUnion_of_directed _ hsm.directed_le]
    refine iSup_le fun k => ?_
    have h1 := (hann _ (hk k)).2
    unfold dlambdaEnergy at h1
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hmon _ ⟨(hk k).1, (hk k).2.trans_lt hρ.2⟩
    linarith
  · have h1 : Tendsto (fun a => A ρ - A a) (𝓝[>] 0) (𝓝 (A ρ - 0)) := tendsto_const_nhds.sub hA0
    rw [sub_zero] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT hρ.1] with a ha
    have h2 : ENNReal.ofReal (A ρ - A a) ≤ energy H (ball 0 1) U := by
      rw [← (hann a ha).2]
      refine le_trans (lintegral_mono_set ?_) (pd_dlambda_le_energy H U _)
      exact Set.diff_subset.trans (ball_subset_ball hρ.2.le)
    exact (ENNReal.ofReal_le_iff_le_toReal hU.2.2.2.ne).1 h2

private theorem pd_eventually_le (C b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, C * Real.exp (-(b * s)) ≤ ε := by
  have h : Tendsto (fun s : ℝ => C * Real.exp (-(b * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -(b * s)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hε))
  exact ⟨s₀, hs₀⟩

/-- A loop limit over a nondegenerate orbit gives a nondegenerate end. -/
private theorem pd_isNondegenerateEnd_of_loops (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (hP : P.IsNondegenerate)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ρ : ℕ → ℝ) (hρ : ∀ k, 0 < ρ k) (hρ0 : Tendsto ρ atTop (𝓝 0))
    (c : ℝ) (hconv : TendstoCInfty (fun k => loopInS H u (cwLoop 0 (ρ k)))
      (fun t => P.x (σ * P.T * t + c))) :
    IsNondegenerateEnd H u cylEnd P σ := by
  obtain ⟨d, c', ha, hw⟩ := isAsymptoticallyCylindricalEnd_of_isNondegenerate H hH J hJ u hu P hP σ
    hσ ρ hρ hρ0 c hconv
  obtain ⟨b, hb, C, s₁, hC⟩ := exists_expDecay_of_isAsymptoticallyCylindricalEnd H hH J hJ u hu P hP
    σ hσ d c' ha hw
  refine ⟨d, c', b / 2, by positivity, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨s₀, hs₀⟩ := pd_eventually_le C b δ hb hδ
    exact ⟨max s₀ s₁, fun s hs t => ((hC s (le_trans (le_max_right _ _) hs) t).1).trans
      (hs₀ s (le_trans (le_max_left _ _) hs))⟩
  · intro δ hδ
    obtain ⟨s₀, hs₀⟩ := pd_eventually_le C (b / 2) δ (by positivity) hδ
    refine ⟨max s₀ s₁, fun s hs t => ?_⟩
    have := (hC s (le_trans (le_max_right _ _) hs) t).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (b / 2 * s) * ‖endW H u cylEnd (s, t) - P.x (σ * P.T * t + c')‖
        ≤ Real.exp (b / 2 * s) * (C * Real.exp (-(b * s))) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = C * Real.exp (-(b / 2 * s)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ δ := hs₀ s (le_trans (le_max_left _ _) hs)

/-- A nondegenerate end transported by a shift of the cylinder coordinate. -/
private theorem pd_shift (H : V 1 → ℝ) (w w' : ℂ → V 1) (e e' : ℝ → ℝ → ℂ) (ℓ : ℝ)
    (he : ∀ s t, w' (e s t) = w (e' (s + ℓ) t)) (P : ReebOrbit H) (ε : ℝ)
    (h : IsNondegenerateEnd H w' e P ε) : IsNondegenerateEnd H w e' P ε := by
  obtain ⟨d, c, b, hb, hA, hW⟩ := h
  refine ⟨d - ε * P.T * ℓ, c, b, hb, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨s₀, hs₀⟩ := hA δ hδ
    refine ⟨s₀ + ℓ, fun s hs t => ?_⟩
    have h1 : ‖endA H w' e (s - ℓ, t) - ε * P.T * (s - ℓ) - d‖ ≤ δ := hs₀ (s - ℓ) (by linarith) t
    have e1 : endA H w' e (s - ℓ, t) = endA H w e' (s, t) := by
      simp only [endA, he, sub_add_cancel]
    rw [e1] at h1
    show ‖endA H w e' (s, t) - ε * P.T * s - (d - ε * P.T * ℓ)‖ ≤ δ
    convert h1 using 2
    ring
  · intro δ hδ
    have hexp := Real.exp_pos (b * ℓ)
    obtain ⟨s₀, hs₀⟩ := hW (δ / Real.exp (b * ℓ)) (div_pos hδ hexp)
    refine ⟨s₀ + ℓ, fun s hs t => ?_⟩
    have h1 : ‖Real.exp (b * (s - ℓ)) • (endW H w' e (s - ℓ, t) - P.x (ε * P.T * t + c))‖ ≤
        δ / Real.exp (b * ℓ) := hs₀ (s - ℓ) (by linarith) t
    have e1 : endW H w' e (s - ℓ, t) = endW H w e' (s, t) := by
      simp only [endW, he, sub_add_cancel]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_div_iff₀ hexp] at h1
    show ‖Real.exp (b * s) • (endW H w e' (s, t) - P.x (ε * P.T * t + c))‖ ≤ δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have e2 : Real.exp (b * s) = Real.exp (b * (s - ℓ)) * Real.exp (b * ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2]
    calc _ = Real.exp (b * (s - ℓ)) * ‖endW H w e' (s, t) - P.x (ε * P.T * t + c)‖ *
          Real.exp (b * ℓ) := by ring
      _ ≤ δ := h1

/-- Asymptotics at a point of energy concentration. -/
private theorem pd_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (C : ℝ) (E₀ : ℝ≥0∞)
    (hE₀ : E₀ < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) (Γ : Finset ℂ)
    (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (u : ℕ → ℂ → V 1) (v : ℂ → V 1)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball 0 1) (u k))
    (huE : ∀ k, energy H (ball 0 1) (u k) ≤ E₀)
    (hv : IsFiniteEnergyCurve H J (ball 0 1 \ (Γ : Set ℂ)) v)
    (hconv : JHolomorphic.TendstoCInftyLocOn u v (ball 0 1 \ (Γ : Set ℂ)))
    (γ : ℝ) (hγ : 0 < γ) (z : ℂ) (hz : z ∈ Γ)
    (hcon : ∀ δ > 0, ∀ᶠ j in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u j)) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt z) Q (-1) := by
  classical
  have hE₀t : E₀ ≠ ⊤ := (hE₀.trans ENNReal.ofReal_lt_top).ne
  have hE₀C : E₀.toReal ≤ C := by
    have hC : 0 ≤ C := by
      by_contra h
      rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le] at hE₀
      exact absurd hE₀ (not_lt.2 (zero_le))
    exact ENNReal.toReal_le_of_le_ofReal hC hE₀.le
  obtain ⟨r, hr, hrb⟩ : ∃ r > 0, ball z r ⊆ ball 0 1 ∩ ((↑(Γ.erase z)) : Set ℂ)ᶜ := by
    have ho : IsOpen (ball (0 : ℂ) 1 ∩ ((↑(Γ.erase z)) : Set ℂ)ᶜ) :=
      isOpen_ball.inter (Γ.erase z).finite_toSet.isClosed.isOpen_compl
    exact Metric.isOpen_iff.1 ho z ⟨hΓ hz, by simp⟩
  have hsub : ball z r \ {z} ⊆ ball 0 1 \ (Γ : Set ℂ) := by
    intro y hy
    refine ⟨(hrb hy.1).1, fun hyΓ => (hrb hy.1).2 ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hy.2, Finset.mem_coe.1 hyΓ⟩)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set U : ℕ → ℂ → V 1 := fun k w => (1 : ℝ) • u k (z + r • w) with hUdef
  set w₂ : ℂ → V 1 := fun w => v (z + (r : ℂ) * w) with hw₂def
  have hw₂ : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) w₂ :=
    (isFiniteEnergyCurve_comp_affine H J z r hr v
      (isFiniteEnergyCurve_mono H J _ _ v hv hsub).1).1
  have hresc := fun k => rescale_isFiniteEnergyCurve H hH J hJ (ball 0 1) isOpen_ball (u k) (hu k) z r
    hr 1 one_pos
  have hmap : ∀ w ∈ ball (0 : ℂ) 1, z + r • w ∈ ball z r := by
    intro w hw
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  have hUmono := fun k => isFiniteEnergyCurve_mono H J _ (ball 0 1) (U k) (hresc k).1
    (fun w hw => (hrb (hmap w hw)).1)
  have hUE : ∀ k, energy H (ball 0 1) (U k) ≤ E₀ := fun k =>
    (hUmono k).2.1.trans (by
      rw [((hresc k).2.2.2 (ball 0 1) subset_rfl isOpen_ball.measurableSet).1]; exact huE k)
  -- the loops
  have hγsm : ∀ ρ : ℝ, ContDiff ℝ ∞ (fun t => z + (r : ℂ) * ccwLoop ρ t) := by
    intro ρ
    refine contDiff_const.add (contDiff_const.mul ?_)
    unfold ccwLoop
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
  have hγmem : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t, z + (r : ℂ) * ccwLoop ρ t ∈
      ball (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro ρ hρ t
    have hn : ‖ccwLoop ρ t‖ = ρ := by
      simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
      rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    refine hsub ⟨?_, ?_⟩
    · have := hmap (ccwLoop ρ t) (by rw [mem_ball_zero_iff, hn]; exact hρ.2)
      rwa [Complex.real_smul] at this
    · intro h0
      have h1 : (r : ℂ) * ccwLoop ρ t = 0 := by simpa using h0
      have h2 := (mul_eq_zero.1 h1).resolve_left hrc
      rw [h2, norm_zero] at hn
      exact hρ.1.ne hn
  have hlim : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k => loopAction H (U k) (ccwLoop ρ)) atTop
      (𝓝 (loopAction H w₂ (ccwLoop ρ))) := by
    intro ρ hρ
    have h1 := tendsto_loopAction_of_tendstoCInftyLocOn H hH _ (pd_isOpen Γ) u v
      (fun k => (hu k).1.mono Set.diff_subset) hv.1 (fun k y hy => (hu k).2.1 y hy.1) hv.2.1 hconv
      _ (hγsm ρ) (hγmem ρ hρ)
    have h2 : ∀ k, loopAction H (u k) (fun t => z + (r : ℂ) * ccwLoop ρ t) =
        loopAction H (U k) (ccwLoop ρ) := by
      intro k
      have : loopInS H (u k) (fun t => z + (r : ℂ) * ccwLoop ρ t) = loopInS H (U k) (ccwLoop ρ) := by
        funext t; simp only [loopInS, hUdef, one_smul, Complex.real_smul]
      simp only [loopAction, this]
    simp only [h2] at h1
    exact h1
  have hup : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, loopAction H w₂ (ccwLoop ρ) ≤ E₀.toReal := by
    intro ρ hρ
    refine le_of_tendsto' (hlim ρ hρ) fun k => ?_
    exact (pd_action_bounds H hH J hJ (U k) (hUmono k).1 hρ).2.trans
      (ENNReal.toReal_mono hE₀t (hUE k))
  have hlow : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, γ ≤ loopAction H w₂ (ccwLoop ρ) := by
    intro ρ hρ
    refine ge_of_tendsto (hlim ρ hρ) ?_
    filter_upwards [hcon (r * ρ) (mul_pos hr hρ.1)] with k hk
    have h1 := (pd_action_bounds H hH J hJ (U k) (hUmono k).1 hρ).1
    have h2 := ((hresc k).2.2.2 (ball 0 1 ∩ ball z (r * ρ)) Set.inter_subset_left
      (isOpen_ball.inter isOpen_ball).measurableSet).2
    have h3 : {w : ℂ | z + r • w ∈ ball 0 1 ∩ ball z (r * ρ)} ⊆ ball 0 ρ := by
      rintro w ⟨-, hw⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hw
      rw [mem_ball_zero_iff]
      exact lt_of_mul_lt_mul_left hw hr.le
    rw [← h2] at hk
    have h4 := (hk.trans_le (lintegral_mono_set h3)).trans_le h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hγ.le).1 h4).le
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), -E₀.toReal ≤ loopAction H w₂ (cwLoop 0 ρ) ∧
      loopAction H w₂ (cwLoop 0 ρ) ≤ -γ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ρ hρ
    rw [pd_cw_ccw H hH J hJ w₂ hw₂ hρ]
    exact ⟨neg_le_neg (hup ρ hρ), neg_le_neg (hlow ρ hρ)⟩
  rcases punctured_disk_asymptotics H hH J hJ w₂ hw₂ with hrem | ⟨Q₀, -, hQ₀, -, -, hseq⟩
  · exfalso
    have h0 := tendsto_loopAction_of_isRemovablePuncture H hH J hJ w₂ hrem
    have := le_of_tendsto h0 (hev.mono fun _ h => h.2)
    linarith
  have hQ₀le : Q₀ ≤ -γ := le_of_tendsto hQ₀ (hev.mono fun _ h => h.2)
  have hQ₀ge : -E₀.toReal ≤ Q₀ := ge_of_tendsto hQ₀ (hev.mono fun _ h => h.1)
  have hQ₀neg : Q₀ < 0 := by linarith
  set ρs : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹ with hρs
  have hρspos : ∀ k, 0 < ρs k := fun k => inv_pos.2 (by positivity)
  have hρslim : Tendsto ρs atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨ψ, hψ, Q, hQT, c₁, hc₁⟩ := hseq ρs hρspos hρslim
  have hQT' : Q.T = -Q₀ := by rw [hQT, abs_of_neg hQ₀neg]
  have hQC : Q.T ≤ C := by linarith
  have hend₂ : IsNondegenerateEnd H w₂ cylEnd Q (-1) := by
    refine pd_isNondegenerateEnd_of_loops H hH J hJ w₂ hw₂ Q (hnd Q hQC) (-1) (Or.inr rfl) _
      (fun k => hρspos (ψ k)) (hρslim.comp hψ.tendsto_atTop) c₁ ?_
    have he : (fun t : ℝ => Q.x (-1 * Q.T * t + c₁)) = fun t : ℝ => Q.x (Q₀ * t + c₁) := by
      funext t
      rw [hQT']
      congr 2
      ring
    rw [he]
    exact hc₁
  refine ⟨Q, hQC, pd_shift H v w₂ cylEnd (cylEndAt z) (-(Real.log r) / (2 * π)) ?_ Q (-1) hend₂⟩
  intro s t
  simp only [hw₂def, cylEnd, cylEndAt, cwLoop]
  congr 1
  have hexp : Real.exp (-(2 * π * (s + -(Real.log r) / (2 * π)))) =
      r * Real.exp (-(2 * π * s)) := by
    have e3 : -(2 * π * (s + -(Real.log r) / (2 * π))) = Real.log r + -(2 * π * s) := by
      field_simp
      ring
    rw [e3, Real.exp_add, Real.exp_log hr]
  rw [hexp]
  push_cast
  ring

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

/-- Behaviour of a punctured disk curve along the unit circle. -/
private theorem pd_boundary_embedded (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hv : IsDiskCurve H J e z₀ K Γ v)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot) :
    (∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), aCoord H (v z) < 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, aCoord H (v z) = 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, Function.Injective (fderivWithin ℝ v (closedBall 0 1) z)) ∧
      Set.InjOn v (sphere (0 : ℂ) 1) := by
  obtain ⟨⟨ρ, hed, hell⟩, -, hS, hL, -⟩ := he
  have hDρ : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hed.2.1
  obtain ⟨hneg, hpos, -⟩ := aCoord_neg_and_boundary_pos_of_isDiskCurve H hH J hJ e ρ hed z₀ K
    (hK₁.trans hDρ) Γ v hv hΓ
  have hsphΓ : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := by
    intro z hz
    rw [← pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    exact pd_loop_mem hv.1 _
  obtain ⟨c, hc⟩ := hv.2.2.2.2.2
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
    exact aCoord_eq_zero_of_mem_energySurface H hH _ (hed.2.2.1 (hDρ (hK₁ h1.1)))
  · intro z hz
    rw [← pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    exact himmt _
  · have hv' : IsDiskCurve H J e z₀ (ball 0 ρ) Γ v :=
      ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, c,
        fun t => ⟨hDρ (hK₁ (hc.1 t).1), (hc.1 t).2⟩, hc.2⟩
    obtain ⟨hcs, -, -⟩ := contDiff_and_transverse_boundary_of_isDiskCurve H hH e ρ hed z₀ hell J hJ Γ
      v hv' himmt c ⟨fun t => ⟨hDρ (hK₁ (hc.1 t).1), (hc.1 t).2⟩, hc.2⟩
    obtain ⟨E, -, -, -, -, hE⟩ := exists_leafExitMap e hed.1 z₀ hell.1
      ((hell.2.1 z₀ (hDρ (ball_subset_closedBall hell.1))).2 rfl) hL hS
    have hinj := (hE c (hcs.of_le (by simp)) (fun t => hK₁ (hc.1 t).1)
      (fun t h => hK₀ (h ▸ (hc.1 t).1)) (fun t => by
        have h1 : HasDerivAt (fun s => e (c s)) (fderiv ℝ e (c t) (deriv c t)) t :=
          ((hed.1.differentiable (by simp) (c t)).hasFDerivAt).comp_hasDerivAt t
            (hcs.differentiable (by simp) t).hasDerivAt
        have h2 : (fun s => v (ccwLoop 1 s)) = fun s => e (c s) := funext fun s => (hc.1 s).2
        have h3 := hpos t
        rw [h2, h1.deriv, (hc.1 t).2] at h3
        exact h3.ne')).2 hc.2
    have hfr : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1, ccwLoop 1 t = z := by
      intro z hz
      refine ⟨Int.fract (Complex.arg z / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      have h1 := pd_loop_periodic.sub_int_mul_eq (x := Complex.arg z / (2 * π))
        ⌊Complex.arg z / (2 * π)⌋
      rw [mul_one] at h1
      rw [Int.fract, h1, pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := hfr x hx
    obtain ⟨t, ht, rfl⟩ := hfr y hy
    have h1 : c s = c t := hed.2.2.2.1 (hDρ (hK₁ (hc.1 s).1)) (hDρ (hK₁ (hc.1 t).1)) (by
      rw [← (hc.1 s).2, ← (hc.1 t).2]; exact hxy)
    rw [hinj hs ht (by simp only [h1])]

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
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K) (Γ : Finset ℂ) (v : ℂ → V 1)
    (hv : IsDiskCurve H J e z₀ K Γ v)
    (hΓ : ∀ z ∈ Γ, Tendsto (fun w => aCoord H (v w)) (𝓝[≠] z) atBot)
    (hpos : 0 < dlambdaEnergy H (ball 0 1 \ (Γ : Set ℂ)) v)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hconv : JHolomorphic.TendstoCInftyLocOn u v (ball 0 1 \ (Γ : Set ℂ))) :
    IsEmbeddedOnDisk Γ v := by
  obtain ⟨hneg, hzero, himmb, hinjb⟩ := pd_boundary_embedded H hH J hJ P e z₀ he K hK₁ hK₀ Γ v hv hΓ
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

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hc : ∀ n, HasDiskBoundary e z₀ K (u n) (c n))
    (hl : ∀ n, SameLeaf e (c n 0) q₁ ∧ SameLeaf e (c n (1 / 4)) q₂ ∧ SameLeaf e (c n (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (v : ℂ → V 1),
      IsDiskCurve H J e z₀ K Γ v ∧
      TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) Γ ∧
      (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt z) Q (-1)) ∧
      (dlambdaEnergy H (ball 0 1 \ Γ) v = 0 ∨ IsEmbeddedOnDisk Γ v) := by
  obtain ⟨φ, hφ, γ, hγ, Γ, v, hΓ, hv, hv0, hconv, hcon⟩ := pd_limit H hH J hJ P e z₀ he K hK hK₁ hK₀
    q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc hl
  have hcurve := pd_limit_isDiskCurve H hH J hJ P e z₀ he (hC.trans ENNReal.ofReal_lt_top) K hK hK₁ hK₀
    (fun n => u (φ n)) (fun n => c (φ n)) (fun n => hu (φ n)) (fun n => hc (φ n)) Γ hΓ v hv hv0 hconv
  have hint := pd_interior hconv
  have hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧
      IsNondegenerateEnd H v (cylEndAt z) Q (-1) := by
    intro z hz
    refine pd_puncture H hH J hJ C (diskArea e) hC hnd Γ hΓ (fun n => u (φ n)) v (fun k => ?_)
      (fun k => pd_energy_le H hH J hJ P e z₀ he K hK₁ (u (φ k)) (hu (φ k)))
      ⟨hv.mono (pd_sub _), fun z hz => hv0 z (pd_sub _ hz), hcurve.2.2.2.1, hcurve.2.2.2.2.1⟩ hint γ hγ
      z hz (hcon z hz)
    have h := (hu (φ k)).1
    refine ⟨h.2.1.mono fun z hz => ⟨ball_subset_closedBall hz, by simp⟩,
      fun z hz => h.2.2.1 z ⟨ball_subset_closedBall hz, by simp⟩,
      fun z hz => h.2.2.2.1 z ⟨hz, by simp⟩, ?_⟩
    simpa using h.2.2.2.2.1
  refine ⟨φ, hφ, Γ, v, hcurve, hconv, hends, ?_⟩
  by_cases h0 : dlambdaEnergy H (ball 0 1 \ Γ) v = 0
  · exact Or.inl h0
  · refine Or.inr (pd_embedded H hH J hJ P e z₀ he K hK₁ hK₀ Γ v hcurve (fun z hz => ?_)
      (pos_iff_ne_zero.2 h0) (fun n => u (φ n)) (fun n => hu (φ n)) hint)
    obtain ⟨Q, -, hQ⟩ := hends z hz
    exact tendsto_aCoord_atBot_of_isNondegenerateEnd H Q v z hQ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), (3.10)–(3.15) and Lemma 3.3; Hryniewicz (2014), § 3.2. Let `e` be a special spanning disk for the prime orbit `P`, of positive area less than `C`, and
suppose every periodic orbit of period at most `C` is nondegenerate. Let `u_n` be embedded `J̃`-holomorphic
disks whose boundary loops lie in `e(K)` for a fixed compact `K` in the closed unit disk, `z₀ ∉ K`, wind once around
`e z₀`, and meet the leaves through three fixed distinct points of the unit circle at `1, i, -1`. Then a
subsequence converges in `C^∞_loc` on the closed disk minus a finite set `Γ` of interior points to a punctured
`J̃`-holomorphic disk `v` with boundary on `e`, whose punctures are negative and asymptotic to orbits of period
at most `C`. Either `∫ v*dλ = 0`, or `v` is an embedding. -/
theorem exists_subseq_tendsto_puncturedDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ K (u n))
    (hc : ∀ n, HasDiskBoundary e z₀ K (u n) (c n))
    (hl : ∀ n, SameLeaf e (c n 0) q₁ ∧ SameLeaf e (c n (1 / 4)) q₂ ∧ SameLeaf e (c n (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Γ : Finset ℂ) (v : ℂ → V 1),
      IsDiskCurve H J e z₀ K Γ v ∧
      TendstoCInftyLocWithin (fun n => u (φ n)) v (closedBall 0 1) Γ ∧
      (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H v (cylEndAt z) Q (-1)) ∧
      (dlambdaEnergy H (ball 0 1 \ Γ) v = 0 ∨ IsEmbeddedOnDisk Γ v) := by
  first
  | exact _root_.solution H hH J hJ P hP e z₀ he C hC hnd K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc hl
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
