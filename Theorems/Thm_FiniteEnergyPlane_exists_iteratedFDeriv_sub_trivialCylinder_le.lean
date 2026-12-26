import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Theorems.Thm_FiniteEnergyPlane_proj_aCoord_exp_smul
import Theorems.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_comp
import Theorems.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto
import Theorems.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_comp_affine
import Theorems.Thm_JHolomorphic_tendstoCInftyLocOn_of_contDiffOn_prod
import Theorems.Thm_JHolomorphic_tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

noncomputable section

/-- The real-linear map `q ↦ -2π (q.1 + i q.2)`. -/
private def midLc : ℝ × ℝ →L[ℝ] ℂ :=
  (-(2 * π : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem midLc_apply (q : ℝ × ℝ) : midLc q = -(2 * π : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  simp [midLc]
  ring

private theorem midLc_add (q c : ℝ × ℝ) :
    Complex.exp (midLc (q + c)) = Complex.exp (midLc q) * Complex.exp (midLc c) := by
  rw [map_add, Complex.exp_add]

private theorem mid_cyl_eq (z : ℂ) (q : ℝ × ℝ) :
    cylEndAt z q.1 q.2 = z + Complex.exp (midLc q) := by
  rw [midLc_apply]
  simp only [cylEndAt, cwLoop]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mid_norm_cyl (q : ℝ × ℝ) : ‖Complex.exp (midLc q)‖ = Real.exp (-(2 * π * q.1)) := by
  rw [Complex.norm_exp, midLc_apply]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
  norm_num

private theorem mid_hasFDerivAt_cyl (z : ℂ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => z + Complex.exp (midLc q))
      (Complex.exp (midLc q) • midLc) q := by
  have h := (midLc.hasFDerivAt (x := q)).cexp
  simpa using h.const_add z

private theorem mid_fderiv_endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ)
    (hd : DifferentiableAt ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))) :
    fderiv ℝ (endCoord H u z) q =
      (fderiv ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))).comp
        (Complex.exp (midLc q) • midLc) := by
  have he : endCoord H u z = (fun y => symplCoord H (u y)) ∘
      (fun q : ℝ × ℝ => z + Complex.exp (midLc q)) := by
    funext q'
    simp only [endCoord, Function.comp_apply, mid_cyl_eq]
  rw [he]
  exact (hd.hasFDerivAt.comp q (mid_hasFDerivAt_cyl z q)).fderiv

private theorem mid_endCoord_eq (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) :
    endCoord H u z q = symplCoord H (u (z + Complex.exp (midLc q))) := by
  simp only [endCoord, mid_cyl_eq]

/-- `y ↦ (aCoord y, proj y)` is smooth on `y ≠ 0` and inverted by `(a, x) ↦ e^{2a} x`. -/
private theorem mid_symplCoord (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ContDiffOn ℝ ∞ (symplCoord H) {y | y ≠ 0} ∧
      ∀ y : V 1, y ≠ 0 → Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  obtain ⟨-, hp, ha, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  refine ⟨ha.prodMk hp, fun y hy => ?_⟩
  exact ((hrep y hy).2).symm

private theorem mid_continuous_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous fun x : (ℂ →L[ℝ] F) × ℂ => x.1.comp (x.2 • midLc) :=
  continuous_fst.clm_comp (continuous_snd.smul continuous_const)

end

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

private theorem deepwin_periodic_shift {H : V 1 → ℝ} (P : ReebOrbit H) (c : ℝ) :
    ∃ c' ∈ Icc (0:ℝ) P.T, ∀ y, P.x (y + c) = P.x (y + c') := by
  have hp : Function.Periodic P.x P.T := P.periodic
  refine ⟨c - ⌊c / P.T⌋ * P.T, ⟨?_, ?_⟩, fun y => ?_⟩
  · have := (le_div_iff₀ P.T_pos).1 (Int.floor_le (c / P.T)); linarith
  · have := (div_lt_iff₀ P.T_pos).1 (Int.lt_floor_add_one (c / P.T)); nlinarith
  · rw [← hp.sub_int_mul_eq ⌊c / P.T⌋ (x := y + c)]
    congr 1; ring

/-- `symplCoord` of a rescaled point. -/
private theorem deepwin_symplCoord_smul (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (d : ℝ) (y : V 1)
    (hy : y ≠ 0) : symplCoord H (Real.exp (2 * d) • y) = symplCoord H y + (d, 0) := by
  obtain ⟨h1, h2⟩ := proj_aCoord_exp_smul H hH d y hy
  refine Prod.ext ?_ ?_
  · show aCoord H _ = aCoord H y + d
    rw [h2]
  · show proj H _ = proj H y + 0
    rw [h1, add_zero]

private theorem deepwin_tendsto_at {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : JHolomorphic.TendstoCInftyLocOn F f O) (x : X) (hx : x ∈ O) (m : ℕ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (F k) x) atTop (𝓝 (iteratedFDeriv ℝ m f x)) :=
  (h {x} (singleton_subset_iff.2 hx) isCompact_singleton m).tendsto_at (mem_singleton x)

private theorem deepwin_tendsto_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : JHolomorphic.TendstoCInftyLocOn F f O) (x : X) (hx : x ∈ O) :
    Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
  have h0 := deepwin_tendsto_at F f O h x hx 0
  have hc := (continuousMultilinearCurryFin0 ℝ X Y).continuous
  simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using (hc.tendsto _).comp h0

private theorem deepwin_const {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (O : Set X) :
    JHolomorphic.TendstoCInftyLocOn (fun _ => f) f O := by
  intro K _ _ m
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun e he => Eventually.of_forall fun _ x _ => by rw [dist_self]; exact he

set_option maxHeartbeats 800000 in
private theorem exists_iteratedFDeriv_sub_trivialCylinder_le_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (k : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < b → ∀ (U : ℂ → V 1) (d c : ℝ),
      ContDiffOn ℝ ∞ U (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, U z ≠ 0) →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) U →
      (∀ z ∈ ball (0 : ℂ) 1,
        dist (symplCoord H (U z)) (-P.T * z.re + d, P.x (-P.T * z.im + c)) ≤ b) →
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => symplCoord H (U ⟨q.1, q.2⟩) -
        (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) 0‖ ≤ θ := by
  by_contra hcon
  push_neg at hcon
  choose p hp hpp U d c hUs hUne hUhol hclose hfail using
    fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity)
  have hx := ReebOrbit.contDiff_x H hH P
  have hinv0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hplim : Tendsto p atTop (𝓝 p₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun m => norm_nonneg _) (fun m => (hpp m).le) hinv0)
  choose c' hc' hcc using fun m => deepwin_periodic_shift P (c m)
  obtain ⟨ci, -, φ, hφ, hclim⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P.T)).tendsto_subseq hc'
  obtain ⟨hJac, -, -, hrep, hJinv⟩ := jtilde_isAlmostComplexOn H hH (J p₀) (hcomp p₀ hp₀)
  obtain ⟨hsc, hscinv⟩ := mid_symplCoord H hH (J p₀) (hcomp p₀ hp₀)
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  -- the rescaled maps and the limit
  set W : ℕ → ℂ → V 1 := fun m z => Real.exp (2 * (-d m)) • U m z with hWdef
  set G : ℝ → ℝ × ℝ → ℝ × V 1 := fun c q => (-P.T * q.1, P.x (-P.T * q.2 + c)) with hG
  set Vi : ℂ → V 1 := fun z => Real.exp (2 * (-P.T * z.re)) • P.x (-P.T * z.im + ci) with hVi
  have hWne : ∀ m, ∀ z ∈ ball (0:ℂ) 1, W m z ≠ 0 := fun m z hz =>
    smul_ne_zero (Real.exp_ne_zero _) (hUne m z hz)
  have hWs : ∀ m, ContDiffOn ℝ ∞ (W m) (ball 0 1) := fun m => (hUs m).const_smul _
  have hWhol : ∀ m, JHolomorphic.IsJHolomorphicOn (Jtilde H (J (p m))) (ball 0 1) (W m) := by
    intro m z hz
    obtain ⟨h1, h2⟩ := hUhol m z hz
    refine ⟨(h1.hasFDerivAt.const_smul (Real.exp (2 * (-d m)))).differentiableAt, ?_⟩
    have hinv := (jtilde_isAlmostComplexOn H hH (J (p m)) (hcomp _ (hp m))).2.2.2.2 (U m z)
      (hUne m z hz) _ (Real.exp_pos (2 * (-d m)))
    have hfd : fderiv ℝ (W m) z = Real.exp (2 * (-d m)) • fderiv ℝ (U m) z :=
      (h1.hasFDerivAt.const_smul (Real.exp (2 * (-d m)))).fderiv
    rw [JHolomorphic.dbarJ, hfd, show W m z = Real.exp (2 * (-d m)) • U m z from rfl, hinv]
    have h3 := congrArg (fun v => Real.exp (2 * (-d m)) • v) h2
    simpa [JHolomorphic.dbarJ, smul_add] using h3
  have hWsc : ∀ m, ∀ z ∈ ball (0:ℂ) 1, symplCoord H (W m z) = symplCoord H (U m z) + (-d m, 0) :=
    fun m z hz => deepwin_symplCoord_smul H hH _ _ (hUne m z hz)
  have hWcl : ∀ m, ∀ z ∈ ball (0:ℂ) 1,
      dist (symplCoord H (W m z)) (G (c' m) (z.re, z.im)) ≤ 1 / ((m : ℝ) + 1) := by
    intro m z hz
    refine le_trans (le_of_eq ?_) (hclose m z hz)
    rw [hWsc m z hz, hcc m]
    rw [show ((-P.T * z.re + d m, P.x (-P.T * z.im + c' m)) : ℝ × V 1) =
      G (c' m) (z.re, z.im) - (-d m, 0) by simp [hG]]
    rw [dist_eq_norm, dist_eq_norm]
    congr 1; abel
  have hPne : ∀ y, P.x y ≠ 0 := fun y h => by
    have h1 := hH.2.2 (P.x y) (P.mem y)
    rw [h] at h1; simp at h1
  have hVne : ∀ z, Vi z ≠ 0 := fun z => smul_ne_zero (Real.exp_ne_zero _) (hPne _)
  have hVc : Continuous Vi := by
    rw [hVi]
    have h1 : Continuous fun z : ℂ => P.x (-P.T * z.im + ci) :=
      hx.continuous.comp (by fun_prop)
    exact (by fun_prop : Continuous fun z : ℂ => Real.exp (2 * (-P.T * z.re))).smul h1
  have hVsc : ∀ z, symplCoord H (Vi z) = G ci (z.re, z.im) := by
    intro z
    have hy := hPne (-P.T * z.im + ci)
    have h1 : symplCoord H (P.x (-P.T * z.im + ci)) = (0, P.x (-P.T * z.im + ci)) := by
      have hone : scaleToS H (P.x (-P.T * z.im + ci)) = 1 := by
        obtain ⟨r, -, hu⟩ := hH.2.1 _ hy
        have e1 := hu 1 ⟨one_pos, by rw [one_smul]; exact P.mem _⟩
        have hex : ∃ r : ℝ, 0 < r ∧ H (r • P.x (-P.T * z.im + ci)) = 1 := (hH.2.1 _ hy).exists
        have e2 := hu (scaleToS H (P.x (-P.T * z.im + ci))) (by
          unfold scaleToS; rw [dif_pos hex]; exact Classical.choose_spec hex)
        rw [e1, e2]
      show (aCoord H _, proj H _) = _
      unfold aCoord proj
      rw [hone]; simp
    rw [hVi]
    simp only
    rw [deepwin_symplCoord_smul H hH _ _ hy, h1]
    simp [hG]
  -- uniform convergence
  have hGu : ∀ e > 0, ∀ᶠ j in atTop, ∀ z ∈ ball (0:ℂ) 1,
      dist (symplCoord H (W (φ j) z)) (symplCoord H (Vi z)) < e := by
    intro e he
    have huc : TendstoUniformlyOn (fun j (t : ℝ) => P.x (t + c' (φ j))) (fun t => P.x (t + ci))
        atTop (Icc (-P.T) P.T) := by
      have hcont : Continuous (fun a : ℝ × ℝ => P.x (a.2 + a.1)) := hx.continuous.comp (by fun_prop)
      have hcmp : IsCompact (Icc (-P.T) P.T) := isCompact_Icc
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      have := hcmp.eventually_forall_of_forall_eventually (x₀ := ci)
        (P := fun c t => dist (P.x (t + ci)) (P.x (t + c)) < e) (fun t _ => by
          have h1 : Continuous (fun a : ℝ × ℝ => dist (P.x (a.2 + ci)) (P.x (a.2 + a.1))) :=
            (hx.continuous.comp (by fun_prop)).dist hcont
          have h2 := h1.tendsto (ci, t)
          simp only [dist_self] at h2
          exact h2.eventually (gt_mem_nhds he))
      exact hclim.eventually this
    have h1 := Metric.tendstoUniformlyOn_iff.1 huc (e / 2) (by positivity)
    have h2 := (hinv0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos he))
    filter_upwards [h1, h2] with j h1 h2 z hz
    have h3 := hWcl (φ j) z hz
    have hzi : -P.T * z.im ∈ Icc (-P.T) P.T := by
      have h4 := abs_le.1 (Complex.abs_im_le_norm z)
      rw [mem_ball_zero_iff] at hz
      have := P.T_pos
      exact ⟨by nlinarith, by nlinarith⟩
    have h5 : dist (G (c' (φ j)) (z.re, z.im)) (symplCoord H (Vi z)) < e / 2 := by
      rw [hVsc]
      simp only [hG, Prod.dist_eq, dist_self]
      refine max_lt (by positivity) ?_
      rw [dist_comm]; exact h1 _ hzi
    simp only [Function.comp_apply] at h2
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hInvc : Continuous (fun a : ℝ × V 1 => Real.exp (2 * a.1) • a.2) := by fun_prop
  have hWV : TendstoUniformlyOn (fun j => W (φ j)) Vi atTop (ball 0 1) := by
    have hKc : IsCompact ((fun z => symplCoord H (Vi z)) '' closedBall (0:ℂ) 1) := by
      refine (isCompact_closedBall _ _).image ?_
      exact hsc.continuousOn.comp_continuous hVc hVne
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have hloc := hKc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × V 1))
      (P := fun a y => dist (Real.exp (2 * y.1) • y.2) (Real.exp (2 * (y + a).1) • (y + a).2) < e)
      (fun y _ => by
        have h1 : Continuous (fun a : (ℝ × V 1) × (ℝ × V 1) =>
            dist (Real.exp (2 * a.2.1) • a.2.2) (Real.exp (2 * (a.2 + a.1).1) • (a.2 + a.1).2)) :=
          (hInvc.comp continuous_snd).dist (hInvc.comp (continuous_snd.add continuous_fst))
        have h2 := h1.tendsto (0, y)
        simp only [add_zero, dist_self] at h2
        exact h2.eventually (gt_mem_nhds he))
    obtain ⟨e', he', hb⟩ := Metric.eventually_nhds_iff.1 hloc
    filter_upwards [hGu e' he'] with j hj z hz
    have h1 := hb (y := symplCoord H (W (φ j) z) - symplCoord H (Vi z))
      (by rw [dist_zero_right, ← dist_eq_norm]; exact hj z hz) _ ⟨z, ball_subset_closedBall hz, rfl⟩
    simp only [add_sub_cancel] at h1
    rwa [hscinv _ (hVne z), hscinv _ (hWne _ z hz)] at h1
  -- C¹ bounds
  have hJν : ∀ j, JHolomorphic.IsAlmostComplexOn (Jtilde H (J (p (φ j)))) {y | y ≠ 0} := fun j =>
    (jtilde_isAlmostComplexOn H hH _ (hcomp _ (hp _))).1
  have hconv := tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsmooth p₀ (hcomp p₀ hp₀)
    (fun j => p (φ j)) (hplim.comp hφ.tendsto_atTop)
  obtain ⟨hVs, -, hD⟩ := JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
    (Jtilde H (J p₀)) (fun j => Jtilde H (J (p (φ j)))) {y | y ≠ 0} hJac hJν hconv (ball 0 1)
    isOpen_ball (fun j => W (φ j)) (fun j => (hWs _).of_le (by simp)) (fun j => hWhol _) Vi
    hVc.continuousOn (fun z _ => hVne z) hWV.tendstoLocallyUniformlyOn
  have hB0 : closedBall (0:ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hDu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hD _ hB0
    (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hVs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hB0)
  have hVK : IsCompact (Vi '' closedBall (0:ℂ) (1 / 2)) := (isCompact_closedBall _ _).image hVc
  have hVKO : Vi '' closedBall (0:ℂ) (1 / 2) ⊆ {y : V 1 | y ≠ 0} := by
    rintro _ ⟨z, -, rfl⟩; exact hVne z
  obtain ⟨ρ, hρ, hρsub⟩ := hVK.exists_cthickening_subset_open hO hVKO
  set K₀ := cthickening ρ (Vi '' closedBall (0:ℂ) (1 / 2)) with hK₀
  have hev := ((Metric.tendstoUniformlyOn_iff.1 hDu 1 one_pos).and
    (Metric.tendstoUniformlyOn_iff.1 hWV ρ hρ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- rescaled domain
  have hhalf : ∀ ζ ∈ ball (0:ℂ) 1, (0:ℂ) + ((1 / 2 : ℝ) : ℂ) * ζ ∈ closedBall (0:ℂ) (1 / 2) := by
    intro ζ hζ
    rw [zero_add, mem_closedBall_zero_iff, norm_mul, Complex.norm_real]
    rw [mem_ball_zero_iff] at hζ
    norm_num; linarith
  set v : ℕ → ℂ → V 1 := fun j ζ => W (φ (j + N)) (0 + ((1 / 2 : ℝ) : ℂ) * ζ) with hv
  have haff : ContDiff ℝ ∞ (fun ζ : ℂ => (0:ℂ) + ((1 / 2 : ℝ) : ℂ) * ζ) := by fun_prop
  have hvs : ∀ j, ContDiffOn ℝ ∞ (v j) (ball 0 1) := fun j =>
    (hWs _).comp haff.contDiffOn fun ζ hζ => hB0 (hhalf ζ hζ)
  have hvhol : ∀ j, JHolomorphic.IsJHolomorphicOn (Jtilde H (J (p (φ (j + N))))) (ball 0 1) (v j) :=
    fun j ζ hζ => JHolomorphic.isJHolomorphicOn_comp_affine _ _ _ (hWhol (φ (j + N))) 0 (1 / 2) ζ
      (hB0 (hhalf ζ hζ))
  have hvmaps : ∀ j, MapsTo (v j) (ball 0 1) K₀ := by
    intro j ζ hζ
    have h1 := (hN (j + N) (by omega)).2 _ (hB0 (hhalf ζ hζ))
    rw [dist_comm] at h1
    exact mem_cthickening_of_dist_le _ _ _ _ ⟨_, hhalf ζ hζ, rfl⟩ h1.le
  have hvbd : ∀ j, ∀ ζ ∈ ball (0:ℂ) 1, ‖fderiv ℝ (v j) ζ‖ ≤ M + 1 := by
    intro j ζ hζ
    have hmem := hhalf ζ hζ
    have hdW : DifferentiableAt ℝ (W (φ (j + N))) (0 + ((1 / 2 : ℝ) : ℂ) * ζ) :=
      (hWhol _ _ (hB0 hmem)).1
    have haf : HasFDerivAt (fun ζ : ℂ => (0:ℂ) + ((1 / 2 : ℝ) : ℂ) * ζ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
      have e : (fun ζ : ℂ => (0:ℂ) + ((1 / 2 : ℝ) : ℂ) * ζ) = fun ζ => (1 / 2 : ℝ) • ζ := by
        funext w; rw [zero_add, Complex.real_smul]
      rw [e]; exact ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    have h1 : fderiv ℝ (v j) ζ = (fderiv ℝ (W (φ (j + N))) (0 + ((1 / 2 : ℝ) : ℂ) * ζ)).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) := (HasFDerivAt.comp (g := W (φ (j + N))) ζ hdW.hasFDerivAt haf).fderiv
    have h2 := (hN (j + N) (by omega)).1 _ hmem
    have h3 := hM _ hmem
    have h4 : ‖fderiv ℝ (W (φ (j + N))) (0 + ((1 / 2 : ℝ) : ℂ) * ζ)‖ ≤ M + 1 := by
      rw [dist_eq_norm, norm_sub_rev] at h2
      have := norm_le_norm_add_norm_sub' (fderiv ℝ (W (φ (j + N))) (0 + ((1 / 2 : ℝ) : ℂ) * ζ))
        (fderiv ℝ Vi (0 + ((1 / 2 : ℝ) : ℂ) * ζ))
      linarith
    rw [h1]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h5 : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      rw [norm_smul]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    calc _ ≤ (M + 1) * 1 := mul_le_mul h4 h5 (norm_nonneg _) ((norm_nonneg _).trans h4)
      _ = M + 1 := mul_one _
  have hconv' : JHolomorphic.TendstoCInftyLocOn (fun j => Jtilde H (J (p (φ (j + N)))))
      (Jtilde H (J p₀)) {y | y ≠ 0} :=
    tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsmooth p₀ (hcomp p₀ hp₀)
      (fun j => p (φ (j + N))) ((hplim.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat N))
  obtain ⟨ψ, hψ, vi, hvis, -, hviK, hvconv⟩ := JHolomorphic.exists_subseq_tendstoCInftyLocOn
    (Jtilde H (J p₀)) (fun j => Jtilde H (J (p (φ (j + N))))) {y | y ≠ 0} K₀ hJac (fun j => hJν _)
    hconv' hVK.cthickening hρsub v (fun j => (hvs j).of_le (by simp)) hvhol hvmaps (M + 1) hvbd
  have hviV : ∀ ζ ∈ ball (0:ℂ) 1, vi ζ = Vi (0 + ((1 / 2 : ℝ) : ℂ) * ζ) := by
    intro ζ hζ
    have h1 := deepwin_tendsto_apply _ _ _ hvconv ζ hζ
    have h2 : Tendsto (fun j => W (φ j) (0 + ((1 / 2 : ℝ) : ℂ) * ζ)) atTop
        (𝓝 (Vi (0 + ((1 / 2 : ℝ) : ℂ) * ζ))) := hWV.tendsto_at (hB0 (hhalf ζ hζ))
    exact tendsto_nhds_unique h1 (h2.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop))
  -- pass to coordinates on `ℝ × ℝ`
  set L : ℝ × ℝ →L[ℝ] ℂ := (2 : ℝ) • Complex.equivRealProdCLM.symm.toContinuousLinearMap with hL
  have hLa : ∀ q : ℝ × ℝ, (0:ℂ) + ((1 / 2 : ℝ) : ℂ) * L q = ⟨q.1, q.2⟩ := fun q => by
    apply Complex.ext <;> simp [hL]
  set Ω : Set (ℝ × ℝ) := L ⁻¹' ball 0 1 with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.preimage L.continuous
  have h0Ω : (0 : ℝ × ℝ) ∈ Ω := by simp [hΩ]
  have hc1 : JHolomorphic.TendstoCInftyLocOn (fun j => symplCoord H ∘ v (ψ j)) (symplCoord H ∘ vi)
      (ball 0 1) :=
    tendstoCInftyLocOn_comp isOpen_ball hO _ _ (fun _ => symplCoord H) (symplCoord H)
      (fun j => hvs _) hvis (fun _ => hsc) hsc (fun j ζ hζ => hρsub (hvmaps _ hζ))
      (fun ζ hζ => hρsub (hviK hζ)) hvconv (deepwin_const _ _)
  have hc2 : JHolomorphic.TendstoCInftyLocOn (fun j => (symplCoord H ∘ v (ψ j)) ∘ L)
      ((symplCoord H ∘ vi) ∘ L) Ω :=
    tendstoCInftyLocOn_comp hΩo isOpen_ball (fun _ => L) L _ _ (fun _ => L.contDiff.contDiffOn)
      L.contDiff.contDiffOn (fun j => hsc.comp (hvs _) (fun ζ hζ => hρsub (hvmaps _ hζ)))
      (hsc.comp hvis (fun ζ hζ => hρsub (hviK hζ))) (fun _ q hq => hq) (fun q hq => hq)
      (deepwin_const _ _) hc1
  set χ : ℕ → ℕ := fun j => φ (ψ j + N) with hχ
  have hGs : ContDiff ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => G a.1 a.2) := by
    refine ContDiff.prodMk (by fun_prop) (hx.comp (by fun_prop))
  have hc3 : JHolomorphic.TendstoCInftyLocOn (fun j => G (c' (χ j))) (G ci) Ω :=
    JHolomorphic.tendstoCInftyLocOn_of_contDiffOn_prod G Ω hΩo hGs.contDiffOn _ ci
      (hclim.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop))
  have heqlim : EqOn ((symplCoord H ∘ vi) ∘ L) (G ci) Ω := by
    intro q hq
    simp only [Function.comp_apply]
    rw [hviV _ hq, hLa, hVsc]
  have hlim0 : iteratedFDeriv ℝ k ((symplCoord H ∘ vi) ∘ L) 0 = iteratedFDeriv ℝ k (G ci) 0 :=
    ((heqlim.eventuallyEq_of_mem (hΩo.mem_nhds h0Ω)).iteratedFDeriv ℝ k).eq_of_nhds
  have ht := (deepwin_tendsto_at _ _ _ hc2 0 h0Ω k).sub (deepwin_tendsto_at _ _ _ hc3 0 h0Ω k)
  rw [hlim0, sub_self] at ht
  obtain ⟨j, hj⟩ := (ht.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hθ))).exists
  have hfj := hfail (χ j)
  have hfun : (fun q : ℝ × ℝ => symplCoord H (U (χ j) ⟨q.1, q.2⟩) -
      (-P.T * q.1 + d (χ j), P.x (-P.T * q.2 + c (χ j)))) =ᶠ[𝓝 0]
      ((symplCoord H ∘ v (ψ j)) ∘ L) - G (c' (χ j)) := by
    filter_upwards [hΩo.mem_nhds h0Ω] with q hq
    have hq1 := hB0 (hhalf _ hq)
    have h1 : v (ψ j) (L q) = W (χ j) ⟨q.1, q.2⟩ := by
      simp only [hv, hχ]; rw [hLa]
    rw [hLa] at hq1
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [h1, hWsc _ _ hq1, hcc]
    refine Prod.ext ?_ ?_
    · simp [hG]; ring
    · simp [hG]
  have hA1 : ContDiffAt ℝ k ((symplCoord H ∘ v (ψ j)) ∘ L) 0 := by
    have : ContDiffOn ℝ ∞ ((symplCoord H ∘ v (ψ j)) ∘ L) Ω :=
      (hsc.comp (hvs _) (fun ζ hζ => hρsub (hvmaps _ hζ))).comp L.contDiff.contDiffOn fun q hq => hq
    exact (this.contDiffAt (hΩo.mem_nhds h0Ω)).of_le (by exact_mod_cast le_top)
  have hA2 : ContDiffAt ℝ k (G (c' (χ j))) 0 :=
    ((hGs.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [(hfun.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_sub_apply hA1 hA2] at hfj
  exact absurd hj (not_lt.2 hfj.le)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

private theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (k : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < b → ∀ (U : ℂ → V 1) (d c : ℝ),
      ContDiffOn ℝ ∞ U (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, U z ≠ 0) →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) U →
      (∀ z ∈ ball (0 : ℂ) 1,
        dist (symplCoord H (U z)) (-P.T * z.re + d, P.x (-P.T * z.im + c)) ≤ b) →
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => symplCoord H (U ⟨q.1, q.2⟩) -
        (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) 0‖ ≤ θ :=
  FiniteEnergyPlane.exists_iteratedFDeriv_sub_trivialCylinder_le_aux H hH J δ hcomp hsmooth p₀ hp₀ P k θ hθ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- `C⁰` closeness to a trivial cylinder gives `C^k` closeness at the centre. Let `S = H⁻¹(1)` be strictly
star-shaped, `p ↦ J p` a smooth family of compatible structures on `ξ` for `‖p‖ < δ`, `‖p₀‖ < δ`, and `P = (x, T)` a
periodic Reeb orbit. For every `k` and `θ > 0` there is `b > 0` such that for `‖p - p₀‖ < b`, every smooth
`J̃_{J p}`-holomorphic `U` on the unit disk avoiding `0`, whose symplectization coordinates are `b`-close to
`s + it ↦ (-Ts + d, x(-Tt + c))` for some `d, c`, has `k`-th derivative at `0` within `θ` of that of this map.
The number `b` does not depend on `U`, `d`, `c` or `p`. -/
theorem exists_iteratedFDeriv_sub_trivialCylinder_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (k : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < b → ∀ (U : ℂ → V 1) (d c : ℝ),
      ContDiffOn ℝ ∞ U (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, U z ≠ 0) →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) U →
      (∀ z ∈ ball (0 : ℂ) 1,
        dist (symplCoord H (U z)) (-P.T * z.re + d, P.x (-P.T * z.im + c)) ≤ b) →
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => symplCoord H (U ⟨q.1, q.2⟩) -
        (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) 0‖ ≤ θ := by
  first
  | exact _root_.solution H hH J δ hcomp hsmooth p₀ hp₀ P k θ hθ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
