import Mathlib
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem inj_of_det {A : ℂ →L[ℝ] ℂ} (hd : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0) : Function.Injective A :=
  LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)))

private theorem zero_fin {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {U : Set ℂ} (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ closure U, X z = 0 → z ∈ U) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) : {z | z ∈ U ∧ X z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hUc fun z hz => subset_closure hz.1
  have hx0 : X x = 0 := by
    have h1 : x ∈ closure {z | X z = 0} := closure_mono (fun z hz => hz.2) hacc.clusterPt.mem_closure
    exact ((isClosed_singleton (x := (0 : ℂ))).preimage hX.continuous).closure_subset h1
  have hd := inj_of_det (hnd x (hfr x hx hx0) hx0)
  have h2 : ∀ᶠ w in 𝓝[≠] x, X w ≠ X x := by
    obtain ⟨C, hC⟩ := (LinearMap.exists_antilipschitzWith (fderiv ℝ X x : ℂ →ₗ[ℝ] ℂ) (LinearMap.ker_eq_bot.2 hd))
    exact (hX.differentiable (by simp) x).hasFDerivAt.eventually_ne ⟨C, hC.2⟩
  rw [accPt_iff_frequently] at hacc
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := (hacc.and_eventually h2).exists
  exact h5 h3 (h4.2.trans hx0.symm)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Manifold

/-- A smooth cutoff function: `1` near the compact set `K`, compact support in the open set `U`. -/
private theorem cld_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨L', hL', hKL', hLU'⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, hr, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ E) (isOpen_interior (s := L)) hL'.isClosed hLU'
  have hsL : tsupport χ ⊆ L := by
    rw [tsupport, hs]; exact closure_minimal interior_subset hL.isClosed
  refine ⟨χ, hχ.contDiff, HasCompactSupport.of_support_subset_isCompact hL (subset_closure.trans hsL),
    hsL.trans hLU, fun x => hr ⟨x, rfl⟩, ?_⟩
  exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hKL') fun x hx => (h1 x).1 (interior_subset hx)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem cld_ne_zero {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

/-- Kernel of the derivative of the radial projection. -/
private theorem cld_ker_proj {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) (w : V 1)
    (hw : fderiv ℝ (proj H) x w = 0) : ∃ c : ℝ, w = c • x := by
  have hx0 := cld_ne_zero hH hx
  have hsc : ∀ y : V 1, y ≠ 0 → 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
    intro y hy
    have h : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
    unfold scaleToS
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hexp : ∀ y : V 1, y ≠ 0 → Real.exp (2 * aCoord H y) • proj H y = y := by
    intro y hy
    have h := (hsc y hy).1
    have : Real.exp (2 * aCoord H y) = (scaleToS H y)⁻¹ := by
      rw [aCoord, show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
        Real.exp_neg, Real.exp_log h]
    rw [this, proj, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  have h := contDiffAt_aCoord_proj H hH x hx0
  have d1 : HasFDerivAt (fun y => Real.exp (2 * aCoord H y))
      (Real.exp (2 * aCoord H x) • ((2 : ℝ) • fderiv ℝ (aCoord H) x)) x :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt.const_mul 2).exp
  have d2 := d1.smul (h.2.differentiableAt (by simp)).hasFDerivAt
  have e1 : (fun y => Real.exp (2 * aCoord H y) • proj H y) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy using hexp y hy
  have e2 := d2.unique ((hasFDerivAt_id x).congr_of_eventuallyEq e1)
  have e3 := congrArg (fun L : V 1 →L[ℝ] V 1 => L w) e2
  have hpx : proj H x = x := by simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    hw, smul_zero, zero_add, ContinuousLinearMap.id_apply, hpx] at e3
  exact ⟨_, e3.symm⟩

/-- The cross product of three vectors of `ℝ⁴`. -/
private noncomputable def cldN (x a b : V 1) : V 1 := fun i : Fin 4 =>
  Matrix.det (Matrix.of ![(Pi.single i 1 : Fin 4 → ℝ), (x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)])

private theorem cldN_apply (x a b y : V 1) :
    Matrix.det (Matrix.of ![(y : Fin 4 → ℝ), (x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)]) = dot (cldN x a b) y := by
  change _ = ∑ i : Fin 4, (cldN x a b : Fin 4 → ℝ) i * (y : Fin 4 → ℝ) i
  rw [Fin.sum_univ_four]
  simp only [cldN]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem cldN_ne_zero {x a b : V 1} (h : LinearIndependent ℝ ![(x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)]) :
    cldN x a b ≠ 0 := by
  intro h0
  have hspan : Submodule.span ℝ (range ![(x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)]) ≠ ⊤ := by
    intro ht
    have h1 := finrank_span_eq_card h
    rw [ht, finrank_top] at h1
    simp at h1
  obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hspan)
  have h2 : LinearIndependent ℝ (Fin.cons y ![(x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)] : Fin 4 → Fin 4 → ℝ) :=
    linearIndependent_finCons.2 ⟨h, hy⟩
  have h3 := (Matrix.linearIndependent_rows_iff_isUnit
    (A := Matrix.of ![(y : Fin 4 → ℝ), (x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)])).1 h2
  have h4 := (Matrix.isUnit_iff_isUnit_det _).1 h3
  rw [cldN_apply, h0] at h4
  simp [dot] at h4

/-- An injective derivative gives local injectivity. -/
private theorem cld_loc_inj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (x : E) (hf : ContDiffAt ℝ ∞ f x)
    (hi : Function.Injective (fderiv ℝ f x)) : ∃ u ∈ 𝓝 x, InjOn f u := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f x : E →ₗ[ℝ] F) (LinearMap.ker_eq_bot.2 hi)
  set L' : F →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have h1 := L'.hasStrictFDerivAt.comp x (hf.hasStrictFDerivAt (by simp))
  have h2 : L'.comp (fderiv ℝ f x) = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    ext v
    exact congrArg (fun M : E →ₗ[ℝ] E => M v) hL
  rw [h2] at h1
  refine ⟨_, (h1.toOpenPartialHomeomorph _).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, fun a ha b hb hab => ?_⟩
  exact (h1.toOpenPartialHomeomorph _).injOn ha hb (by
    simp only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, Function.comp, hab])

/-- Thickening of an immersed disk inside the level. -/
private theorem cld_thick (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ R : ℝ)
    (he : IsImmersedDisk H e ρ) (hRρ : R < ρ) :
    ∃ (P : ℂ × ℝ → V 1) (U : Set (ℂ × ℝ)), IsOpen U ∧ (∀ z ∈ closedBall (0 : ℂ) R, (z, (0 : ℝ)) ∈ U) ∧
      ContDiffOn ℝ ∞ P U ∧ (∀ p ∈ U, H (P p) = 1) ∧ (∀ z ∈ ball (0 : ℂ) ρ, P (z, 0) = e z) ∧
      (∀ p ∈ U, Function.Injective (fderiv ℝ P p)) ∧ (InjOn e (ball 0 ρ) → InjOn P U) := by
  obtain ⟨hes, hρ, hmap, hdinj⟩ := he
  have hed : Differentiable ℝ e := hes.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hdH : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hmap hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  set n : ℂ → V 1 := fun z => cldN (e z) (ds e z) (dt e z) with hn
  have hns : ContDiff ℝ ∞ n := by
    have h1 : ContDiff ℝ ∞ (ds e) := (hes.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ (dt e) := (hes.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [contDiff_pi] at h1 h2
    have h3 := contDiff_pi.1 hes
    refine contDiff_pi.2 fun i => ?_
    change ContDiff ℝ ∞ fun z => Matrix.det (Matrix.of ![(Pi.single i 1 : Fin 4 → ℝ), (e z : Fin 4 → ℝ), (ds e z : Fin 4 → ℝ), (dt e z : Fin 4 → ℝ)])
    simp only [Matrix.det_apply']
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun j _ => ?_)
    generalize σ j = k
    fin_cases k
    · exact (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ => (Pi.single i 1 : Fin 4 → ℝ) j)
    · exact h3 _
    · exact h1 _
    · exact h2 _
  set T : ℂ × ℝ → V 1 := fun p => e p.1 + p.2 • n p.1 with hT
  have hTs : ContDiff ℝ ∞ T := (hes.comp contDiff_fst).add (contDiff_snd.smul (hns.comp contDiff_fst))
  set U₀ : Set (ℂ × ℝ) := {p | T p ≠ 0} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_ne.preimage hTs.continuous
  set P : ℂ × ℝ → V 1 := fun p => proj H (T p) with hP
  have hPs : ∀ p ∈ U₀, ContDiffAt ℝ ∞ P p := fun p hp =>
    (contDiffAt_aCoord_proj H hH _ hp).2.comp p hTs.contDiffAt
  have hT0 : ∀ z, T (z, 0) = e z := fun z => by simp [hT]
  have hz0 : ∀ z ∈ ball (0 : ℂ) ρ, (z, (0 : ℝ)) ∈ U₀ := fun z hz => by
    simp only [hU₀, mem_setOf_eq, hT0]; exact cld_ne_zero hH (hmap hz)
  have hP0 : ∀ z ∈ ball (0 : ℂ) ρ, P (z, 0) = e z := fun z hz => by
    simp only [hP, hT0]
    simpa using proj_smul_eq_of_mem_energySurface H hH (e z) (hmap hz) 1 one_pos
  have hTd : ∀ z (w : ℂ × ℝ), fderiv ℝ T (z, 0) w = fderiv ℝ e z w.1 + w.2 • n z := by
    intro z w
    have h1 : HasFDerivAt (fun p : ℂ × ℝ => e p.1) ((fderiv ℝ e z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, (0 : ℝ)) :=
      HasFDerivAt.comp (g := e) (f := Prod.fst) (z, (0 : ℝ)) (hed z).hasFDerivAt hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℂ × ℝ => n p.1) ((fderiv ℝ n z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, (0 : ℝ)) :=
      HasFDerivAt.comp (g := n) (f := Prod.fst) (z, (0 : ℝ)) (hns.differentiable (by simp) z).hasFDerivAt hasFDerivAt_fst
    have h3 : HasFDerivAt (fun p : ℂ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (z, (0 : ℝ)) := hasFDerivAt_snd
    have h4 := h1.add (h3.smul h2)
    have h5 : fderiv ℝ T (z, 0) = _ := h4.fderiv
    rw [h5]
    simp
  have hPinj : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ P (z, 0)) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hx : H (e z) = 1 := hmap hz
    have h1 : fderiv ℝ P (z, 0) = (fderiv ℝ (proj H) (T (z, 0))).comp (fderiv ℝ T (z, 0)) :=
      fderiv_comp (z, (0 : ℝ)) ((contDiffAt_aCoord_proj H hH _ (hz0 z hz)).2.differentiableAt (by simp))
        (hTs.differentiable (by simp) _)
    rw [h1, ContinuousLinearMap.comp_apply, hT0] at hw
    obtain ⟨c, hc⟩ := cld_ker_proj hH hx _ hw
    rw [hTd] at hc
    have hli : LinearIndependent ℝ ![(e z : Fin 4 → ℝ), (ds e z : Fin 4 → ℝ), (dt e z : Fin 4 → ℝ)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have hg' : g 0 • e z + (g 1 • ds e z + g 2 • dt e z) = 0 := by rw [← add_assoc]; exact hg
      have k1 := congrArg (fderiv ℝ H (e z)) hg'
      rw [map_add, map_smul, map_add, map_smul, map_smul, map_zero, ds, dt, hdH z hz, hdH z hz, smul_zero, smul_zero,
        add_zero, add_zero, smul_eq_mul] at k1
      have g0 : g 0 = 0 := (mul_eq_zero.1 k1).resolve_right (hH.2.2 _ hx).ne'
      rw [g0, zero_smul, zero_add] at hg'
      have k2 : fderiv ℝ e z (g 1 • (1 : ℂ) + g 2 • Complex.I) = 0 := by
        rw [map_add, map_smul, map_smul]; exact hg'
      have k3 := (injective_iff_map_eq_zero _).1 (hdinj z hz) _ k2
      have g1 : g 1 = 0 := by simpa using congrArg Complex.re k3
      have g2 : g 2 = 0 := by simpa using congrArg Complex.im k3
      intro i
      fin_cases i
      · exact g0
      · exact g1
      · exact g2
    have hN := cldN_ne_zero hli
    have ha : ∀ y, dot (n z) y = Matrix.det (Matrix.of ![(y : Fin 4 → ℝ), (e z : Fin 4 → ℝ), (ds e z : Fin 4 → ℝ), (dt e z : Fin 4 → ℝ)]) :=
      fun y => (cldN_apply _ _ _ _).symm
    have hdl : ∀ (u v : V 1) (s t : ℝ), dot (n z) (s • u + t • v) = s * dot (n z) u + t * dot (n z) v := by
      intro u v s t
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hx1 : dot (n z) (e z) = 0 := by rw [ha]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
    have ha1 : dot (n z) (ds e z) = 0 := by rw [ha]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    have hb1 : dot (n z) (dt e z) = 0 := by rw [ha]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
    have hwd : fderiv ℝ e z w.1 = w.1.re • ds e z + w.1.im • dt e z := by
      conv_lhs => rw [show w.1 = w.1.re • (1 : ℂ) + w.1.im • Complex.I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]; rfl
    have hnn : 0 < dot (n z) (n z) := by
      have h0 : 0 ≤ dot (n z) (n z) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne h0 fun h => hN ?_
      funext i
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm i (Finset.mem_univ i))
    have hs : w.2 = 0 := by
      have h2 := congrArg (dot (n z)) hc
      rw [hwd] at h2
      have h3 := hdl (w.1.re • ds e z + w.1.im • dt e z) (n z) 1 w.2
      rw [one_smul, one_mul, hdl, ha1, hb1] at h3
      have h4 := hdl (e z) (e z) c 0
      rw [zero_smul, add_zero, hx1] at h4
      rw [h3, h4] at h2
      have : w.2 * dot (n z) (n z) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hnn.ne'
    rw [hs, zero_smul, add_zero] at hc
    have h5 := hdH z hz w.1
    rw [hc, map_smul, smul_eq_mul] at h5
    have hc0 : c = 0 := (mul_eq_zero.1 h5).resolve_right (hH.2.2 _ hx).ne'
    rw [hc0, zero_smul] at hc
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (hdinj z hz) _ hc) hs
  set K₀ : Set (ℂ × ℝ) := (fun z : ℂ => (z, (0 : ℝ))) '' closedBall 0 R with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_closedBall _ _).image (by fun_prop)
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  have hev : ∀ᶠ p in 𝓝ˢ K₀, p ∈ U₀ ∧ Function.Injective (fderiv ℝ P p) := by
    rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨z, hz, rfl⟩
    have h0 := hz0 z (hsub hz)
    refine (Filter.eventually_of_mem (hU₀o.mem_nhds h0) fun _ h => h).and ?_
    have hc : ContinuousAt (fderiv ℝ P) (z, 0) := ((hPs _ h0).fderiv_right (m := 0) (by simp)).continuousAt
    exact hc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (hPinj z (hsub hz)))
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ 𝓝ˢ K₀, InjOn e (ball 0 ρ) → InjOn P t := by
    by_cases hi : InjOn e (ball 0 ρ)
    · obtain ⟨t, ht, h⟩ := InjOn.exists_mem_nhdsSet (f := P) (s := K₀) (by
        rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
        rw [hP0 z (hsub hz), hP0 w (hsub hw)] at h
        rw [hi (hsub hz) (hsub hw) h]) hK₀c
        (by rintro _ ⟨z, hz, rfl⟩; exact (hPs _ (hz0 z (hsub hz))).continuousAt)
        (by rintro _ ⟨z, hz, rfl⟩; exact cld_loc_inj P _ (hPs _ (hz0 z (hsub hz))) (hPinj z (hsub hz)))
      exact ⟨t, ht, fun _ => h⟩
    · exact ⟨univ, univ_mem, fun h => absurd h hi⟩
  obtain ⟨U, hUo, hKU, hU⟩ := eventually_nhdsSet_iff_exists.1 (hev.and (Filter.eventually_of_mem ht fun _ h => h))
  exact ⟨P, U, hUo, fun z hz => hKU ⟨z, hz, rfl⟩, fun p hp => (hPs p (hU p hp).1.1).contDiffWithinAt,
    fun p hp => proj_mem_energySurface H hH _ (hU p hp).1.1, hP0, fun p hp => (hU p hp).1.2,
    fun hi => (hti hi).mono fun p hp => (hU p hp).2⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- A small change does not increase the number of zeros when these are nondegenerate. -/
private theorem zero_count {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {U : Set ℂ} (hUc : IsCompact (closure U)) (hU : IsOpen U)
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), {z | z ∈ U ∧ X z + a • g z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard := by
  classical
  set Z := {z | z ∈ U ∧ X z = 0} with hZ
  by_cases hfin : Z.Finite
  swap
  · refine Eventually.of_forall fun a => ?_
    rw [Set.Infinite.encard_eq hfin]; exact le_top
  let M : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, X p.2 + p.1 • g p.2)
  have hM : ContDiff ℝ ∞ M := contDiff_fst.prodMk ((hX.comp contDiff_snd).add (contDiff_fst.smul (hg.comp contDiff_snd)))
  have hloc : ∀ z ∈ Z, ∃ A ∈ 𝓝 (0 : ℝ), ∃ B, IsOpen B ∧ z ∈ B ∧ ∀ a ∈ A, ∀ w ∈ B, ∀ w' ∈ B, X w + a • g w = 0 → X w' + a • g w' = 0 → w = w' := by
    intro z hz
    have hinj : Function.Injective (fderiv ℝ M (0, z)) := by
      have h1 : HasFDerivAt M ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ X z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) +
          ((0 : ℝ) • (fderiv ℝ g z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) + (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (g z)))) (0, z) := by
        have a1 : HasFDerivAt (fun p : ℝ × ℂ => X p.2) ((fderiv ℝ X z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, z) :=
          ((hX.differentiable (by simp) z).hasFDerivAt).comp ((0 : ℝ), z) hasFDerivAt_snd
        have a2 : HasFDerivAt (fun p : ℝ × ℂ => g p.2) ((fderiv ℝ g z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, z) :=
          ((hg.differentiable (by simp) z).hasFDerivAt).comp ((0 : ℝ), z) hasFDerivAt_snd
        exact hasFDerivAt_fst.prodMk (a1.add (hasFDerivAt_fst.smul a2))
      rw [h1.fderiv]
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨a, v⟩ h2
      have h3 : a = 0 := by simpa using congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      subst h3
      have h5 : fderiv ℝ X z v = 0 := by simpa using h4
      rw [inj_of_det (hnd z hz.1 hz.2) (h5.trans (map_zero _).symm)]; rfl
    obtain ⟨S, hS, hSi⟩ := cld_loc_inj M (0, z) hM.contDiffAt hinj
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hS
    obtain ⟨B', hB', hBo, hzB⟩ := _root_.mem_nhds_iff.1 hB
    refine ⟨A, hA, B', hBo, hzB, fun a ha w hw w' hw' h4 h5 => ?_⟩
    have : ((a, w) : ℝ × ℂ) = (a, w') := hSi (hAB ⟨ha, hB' hw⟩) (hAB ⟨ha, hB' hw'⟩) (show M (a, w) = M (a, w') by simp only [M]; rw [h4, h5])
    exact congrArg Prod.snd this
  choose! A hA B hBo hzB hAB using hloc
  have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ Z, a ∈ A z := (Filter.eventually_all_finite hfin).2 fun z hz => hA z hz
  have h2 : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ w ∈ closure U \ ⋃ z ∈ Z, B z, X w + a • g w ≠ 0 := by
    refine (hUc.diff (isOpen_biUnion fun z hz => hBo z hz)).eventually_forall_of_forall_eventually fun w hw => ?_
    have h3 : X w ≠ 0 := fun h0 => by
      by_cases hwU : w ∈ U
      · exact hw.2 (mem_biUnion (show w ∈ Z from ⟨hwU, h0⟩) (hzB w ⟨hwU, h0⟩))
      · exact hfr w ⟨hw.1, fun h => hwU (interior_subset h)⟩ h0
    have h4 : Continuous fun q : ℝ × ℂ => X q.2 + q.1 • g q.2 := (hX.continuous.comp continuous_snd).add (continuous_fst.smul (hg.continuous.comp continuous_snd))
    exact (h4.tendsto (0, w)).eventually (isOpen_ne.mem_nhds (by simpa using h3))
  filter_upwards [h1, h2] with a ha hb
  have h3 : ∀ w ∈ {z | z ∈ U ∧ X z + a • g z = 0}, ∃ z ∈ Z, w ∈ B z := fun w hw => by
    by_contra hcon
    push Not at hcon
    refine hb w ⟨subset_closure hw.1, fun h => ?_⟩ hw.2
    obtain ⟨z, hz, h4⟩ := mem_iUnion₂.1 h
    exact hcon z hz h4
  choose! f hf hfB using h3
  refine Set.encard_le_encard_of_injOn (f := f) (fun w hw => hf w hw) fun w hw w' hw' h4 => ?_
  exact hAB (f w) (hf w hw) a (ha _ (hf w hw)) w (hfB w hw) w' (by rw [h4]; exact hfB w' hw') hw.2 hw'.2

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem zc_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), {z | z ∈ U ∧ X z + a • g z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard :=
  zero_count hX hUc hU hfr hnd hg

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), {z | z ∈ U ∧ X z + a • g z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard :=
  zc_aux X hX U hU hUc hfr hnd g hg

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Small perturbations do not increase the number of nondegenerate zeros. Let `X`, `g` be smooth planar fields and `U` an open set with compact closure such that `X` has no
zeros on the frontier of `U` and only nondegenerate zeros in `U`. For small `a` the field `X + a • g` has at most as many zeros in `U` as `X`. -/
theorem eventually_encard_zeros_le (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (U : Set ℂ) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ frontier U, X z ≠ 0) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ a in 𝓝 (0 : ℝ), {z | z ∈ U ∧ X z + a • g z = 0}.encard ≤ {z | z ∈ U ∧ X z = 0}.encard := by
  first
  | exact _root_.solution X hX U hU hUc hfr hnd g hg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
