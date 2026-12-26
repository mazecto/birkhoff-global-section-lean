import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_comp_affine
import Theorems.Thm_FiniteEnergyPlane_tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound
import Theorems.Thm_FiniteEnergyPlane_exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Operations

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The half-disk `{|z| < 1, Im z ≥ 0}`. -/
private abbrev aprD : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}

private abbrev aprD0 : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}

private theorem aprD0_open : IsOpen aprD0 :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private theorem aprD_convex : Convex ℝ aprD := by
  have h1 : aprD = ball (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := by
    ext z; simp [aprD]
  rw [h1]
  exact (convex_ball _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear 0)

private theorem aprD_unique : UniqueDiffOn ℝ aprD := by
  refine uniqueDiffOn_convex aprD_convex ⟨Complex.I / 2, ?_⟩
  refine mem_interior.2 ⟨aprD0, fun z hz => ⟨hz.1, hz.2.le⟩, aprD0_open, ?_, ?_⟩
  · simp; norm_num
  · simp

private theorem aprD0_nhds {z : ℂ} (hz : z ∈ aprD0) : aprD ∈ 𝓝 z :=
  Filter.mem_of_superset (aprD0_open.mem_nhds hz) fun _ hx => ⟨hx.1, hx.2.le⟩

private theorem apr_hasFDerivAt_affine (a : ℂ) (c : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun ζ : ℂ => a + (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have e : (fun ζ : ℂ => (c : ℂ) * ζ) = fun ζ => c • ζ := by
      funext w; simp [Complex.real_smul]
    rw [e]
    exact (hasFDerivAt_id ζ).const_smul c
  simpa using h1.const_add a

private theorem apr_fderivWithin_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (a : ℂ) (c : ℝ) (S T : Set ℂ) (hS : UniqueDiffOn ℝ S) (ζ : ℂ) (hζ : ζ ∈ S)
    (hm : MapsTo (fun ζ : ℂ => a + (c : ℂ) * ζ) S T)
    (hf : DifferentiableWithinAt ℝ f T (a + (c : ℂ) * ζ)) :
    fderivWithin ℝ (fun ζ => f (a + (c : ℂ) * ζ)) S ζ =
      c • fderivWithin ℝ f T (a + (c : ℂ) * ζ) := by
  have h := hf.hasFDerivWithinAt.comp ζ (apr_hasFDerivAt_affine a c ζ).hasFDerivWithinAt hm
  rw [show (fun ζ => f (a + (c : ℂ) * ζ)) = f ∘ (fun ζ => a + (c : ℂ) * ζ) from rfl,
    h.fderivWithin (hS ζ hζ)]
  ext v
  simp

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem aprc_fderivWithin_eq_curry {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℂ → Y) (S : Set ℂ) (x : ℂ) (hx : UniqueDiffWithinAt ℝ S x) :
    fderivWithin ℝ f S x = continuousMultilinearCurryFin1 ℝ ℂ Y (iteratedFDerivWithin ℝ 1 f S x) := by
  ext v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply hx]
  rfl

private theorem tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn_aux {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E))) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) → ContinuousOn v D → Set.MapsTo v D O →
    TendstoLocallyUniformlyOn u v atTop D →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K →
      TendstoUniformlyOn (fun ν => fderivWithin ℝ (u ν) D) (fderivWithin ℝ v D) atTop K := by
  intro D D₀ hu hhol hb hv hvO hlim
  have hDu : UniqueDiffOn ℝ D := aprD_unique
  have hD₀D : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  have hFcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  -- the statement on `|z| ≤ s`
  have key : ∀ s : ℝ, 0 ≤ s → s < 1 → (∀ z ∈ D, ‖z‖ ≤ s → ContDiffWithinAt ℝ ∞ v D z) ∧
      TendstoUniformlyOn (fun ν => fderivWithin ℝ (u ν) D) (fderivWithin ℝ v D) atTop
        (closedBall (0 : ℂ) s ∩ {z : ℂ | 0 ≤ z.im}) := by
    intro s hs0 hs1
    set r : ℝ := (s + 1) / 2 with hrdef
    have hr0 : 0 < r := by rw [hrdef]; linarith
    have hr1 : r < 1 := by rw [hrdef]; linarith
    have hsr : s < r := by rw [hrdef]; linarith
    obtain ⟨M, hM⟩ := exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn J Jν O hJ hJν
      hconv L hL u v hu hhol hb hv hvO hlim r hr1
    set C : Set ℂ := closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} with hCdef
    have hCc : IsCompact C := (isCompact_closedBall _ _).inter_right hFcl
    have hCD : C ⊆ D := fun w hw => ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw.1) hr1, hw.2⟩
    have hvC : IsCompact (v '' C) := hCc.image_of_continuousOn (hv.mono hCD)
    obtain ⟨δ, hδ, hδO⟩ := hvC.exists_cthickening_subset_open hJ.1
      (by rintro _ ⟨w, hw, rfl⟩; exact hvO (hCD hw))
    have hunif : TendstoUniformlyOn u v atTop C :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hCc).1 (hlim.mono hCD)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hM.and (Metric.tendstoUniformlyOn_iff.1 hunif δ hδ))
    set p : ℂ → ℂ := fun x => 0 + (r : ℂ) * x with hpdef
    have hpn : ∀ x, ‖p x‖ = r * ‖x‖ := fun x => by
      simp only [hpdef, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hpim : ∀ x, (p x).im = r * x.im := fun x => by
      simp only [hpdef, zero_add, Complex.im_ofReal_mul]
    have hpC : MapsTo p D C := fun x hx => by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hpn]; nlinarith [hx.1]
      · show 0 ≤ (p x).im
        rw [hpim]; exact mul_nonneg hr0.le hx.2
    have hpD : MapsTo p D D := fun x hx => hCD (hpC hx)
    have hpD₀ : ∀ x ∈ D₀, p x ∈ D₀ := fun x hx =>
      ⟨(hpD (hD₀D hx)).1, by rw [hpim]; exact mul_pos hr0 hx.2⟩
    have hd1 : ∀ ν, ∀ w ∈ D, DifferentiableWithinAt ℝ (u ν) D w := fun ν w hw =>
      (hu ν).differentiableOn one_ne_zero w hw
    have hpcd : ContDiffOn ℝ 1 p D :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    have hfd : ∀ ν, ∀ x ∈ D, fderivWithin ℝ (fun x => u ν (p x)) D x =
        r • fderivWithin ℝ (u ν) D (p x) := fun ν x hx =>
      apr_fderivWithin_affine (u ν) 0 r D D hDu x hx hpD (hd1 _ _ (hpD hx))
    obtain ⟨hVs, hT⟩ := tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound J
      (fun k => Jν (k + N)) O (cthickening δ (v '' C)) hJ (fun k => hJν _)
      (fun K hK hKc m => by
        have := hconv K hK hKc m
        rw [Metric.tendstoUniformlyOn_iff] at this ⊢
        exact fun e he => (tendsto_add_atTop_nat N).eventually (this e he)) L hL
      hvC.cthickening hδO (fun k x => u (k + N) (p x)) (fun x => v (p x))
      (fun k => (hu _).comp hpcd hpD)
      (fun k x hx => JHolomorphic.isJHolomorphicOn_comp_affine _ D₀ _ (hhol _) 0 r x (hpD₀ x hx))
      (fun k x hx => mem_cthickening_of_dist_le _ _ δ _ ⟨_, hpC hx, rfl⟩ (by
        rw [dist_comm]; exact ((hN (k + N) (by omega)).2 _ (hpC hx)).le))
      (fun k x hx hx0 => hb _ _ (hpD hx) (by rw [hpim, hx0, mul_zero]))
      ⟨r * M, fun k x hx => by
        rw [← fderivWithin_of_mem_nhds (aprD0_nhds hx), hfd _ x (hD₀D hx), norm_smul,
          Real.norm_eq_abs, abs_of_pos hr0]
        exact mul_le_mul_of_nonneg_left ((hN (k + N) (by omega)).1 _ (hpD (hD₀D hx))
          (mem_closedBall_zero_iff.1 (hpC (hD₀D hx)).1)) hr0.le⟩
      (fun x hx => (hunif.tendsto_at (hpC hx)).comp (tendsto_add_atTop_nat N))
    -- back
    set q : ℂ → ℂ := fun w => 0 + ((r⁻¹ : ℝ) : ℂ) * w with hqdef
    have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hpq : ∀ w, p (q w) = w := fun w => by
      simp only [hpdef, hqdef]; push_cast; field_simp; ring
    have hqn : ∀ w, ‖q w‖ = r⁻¹ * ‖w‖ := fun w => by
      simp only [hqdef, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr0)]
    have hqim : ∀ w, (q w).im = r⁻¹ * w.im := fun w => by
      simp only [hqdef, zero_add, Complex.im_ofReal_mul]
    have hqD : MapsTo q (D ∩ ball 0 r) D := fun w hw => by
      refine ⟨?_, ?_⟩
      · rw [hqn, inv_mul_lt_iff₀ hr0, mul_one]; exact mem_ball_zero_iff.1 hw.2
      · rw [hqim]; exact mul_nonneg (inv_pos.2 hr0).le hw.1.2
    have hvs : ∀ z ∈ D, ‖z‖ ≤ s → ContDiffWithinAt ℝ ∞ v D z := by
      intro z hz hzs
      have h1 : ContDiffOn ℝ ∞ (fun w => v (p (q w))) (D ∩ ball 0 r) :=
        hVs.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hqD
      have h2 : (fun w => v (p (q w))) = v := by funext w; rw [hpq]
      rw [h2] at h1
      have hzb : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (lt_of_le_of_lt hzs hsr)
      exact (contDiffWithinAt_inter (isOpen_ball.mem_nhds hzb)).1 (h1 z ⟨hz, hzb⟩)
    refine ⟨hvs, ?_⟩
    have hK' : IsCompact (closedBall (0 : ℂ) (r⁻¹ * s) ∩ {z : ℂ | 0 ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right hFcl
    have hK'D : closedBall (0 : ℂ) (r⁻¹ * s) ∩ {z : ℂ | 0 ≤ z.im} ⊆ D := fun x hx =>
      ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.1)
        (by rw [inv_mul_lt_iff₀ hr0, mul_one]; exact hsr), hx.2⟩
    have hT1 := hT _ hK'D hK' 1
    rw [Metric.tendstoUniformlyOn_iff] at hT1 ⊢
    intro e he
    have h1 := hT1 (r * e) (mul_pos hr0 he)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 h1
    filter_upwards [eventually_ge_atTop (N₂ + N)] with ν hν w hw
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + N := ⟨ν - N, by omega⟩
    have hws : ‖w‖ ≤ s := mem_closedBall_zero_iff.1 hw.1
    have hwD : w ∈ D := ⟨lt_of_le_of_lt hws hs1, hw.2⟩
    have hqK : q w ∈ closedBall (0 : ℂ) (r⁻¹ * s) ∩ {z : ℂ | 0 ≤ z.im} := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hqn]
        exact mul_le_mul_of_nonneg_left hws (inv_pos.2 hr0).le
      · show 0 ≤ (q w).im
        rw [hqim]; exact mul_nonneg (inv_pos.2 hr0).le hw.2
    have hqwD := hK'D hqK
    have h2 := hN₂ k (by omega) (q w) hqK
    have hfv : fderivWithin ℝ (fun x => v (p x)) D (q w) = r • fderivWithin ℝ v D (p (q w)) :=
      apr_fderivWithin_affine v 0 r D D hDu (q w) hqwD hpD (by
        have h3 : p (q w) = w := hpq w
        have h4 := (hvs w hwD hws).differentiableWithinAt (by simp)
        rw [← h3] at h4; exact h4)
    have h5 := (continuousMultilinearCurryFin1 ℝ ℂ E).dist_map
      (iteratedFDerivWithin ℝ 1 (fun x => v (p x)) D (q w))
      (iteratedFDerivWithin ℝ 1 (fun x => u (k + N) (p x)) D (q w))
    have a1 := aprc_fderivWithin_eq_curry (fun x => v (p x)) D (q w) (hDu _ hqwD)
    have a2 := aprc_fderivWithin_eq_curry (fun x => u (k + N) (p x)) D (q w) (hDu _ hqwD)
    rw [hfv, hpq] at a1
    rw [hfd _ _ hqwD, hpq] at a2
    have h6 := (congrArg₂ dist a1 a2).trans_lt (lt_of_eq_of_lt h5 h2)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, ← dist_eq_norm] at h6
    exact lt_of_mul_lt_mul_left h6 hr0.le
  refine ⟨fun z hz => (key ‖z‖ (norm_nonneg _) hz.1).1 z hz le_rfl, fun K hK hKc => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  · obtain ⟨z₁, hz₁, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    exact (key ‖z₁‖ (norm_nonneg _) (hK hz₁).1).2.mono fun z hz =>
      ⟨mem_closedBall_zero_iff.2 (hmax hz), (hK hz).2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E))) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) → ContinuousOn v D → Set.MapsTo v D O →
    TendstoLocallyUniformlyOn u v atTop D →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K →
      TendstoUniformlyOn (fun ν => fderivWithin ℝ (u ν) D) (fderivWithin ℝ v D) atTop K :=
  tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn_aux J Jν O hJ hJν hconv L hL u v

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic half-disks is `C¹` convergence up to the boundary. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional space
`E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with `u_ν(z) ∈ L` for
real `z`. If `u_ν → v` locally uniformly on `D⁺`, where `v` is continuous with values in `O`, then `v` is
`C^∞` on `D⁺` and the derivatives of `u_ν` within `D⁺` converge to that of `v`, uniformly on compact
subsets of `D⁺`. No energy or derivative bound is assumed. -/
theorem tendstoUniformlyOn_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E))) (u : ℕ → ℂ → E) (v : ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) → ContinuousOn v D → Set.MapsTo v D O →
    TendstoLocallyUniformlyOn u v atTop D →
    ContDiffOn ℝ ∞ v D ∧ ∀ K ⊆ D, IsCompact K →
      TendstoUniformlyOn (fun ν => fderivWithin ℝ (u ν) D) (fderivWithin ℝ v D) atTop K := by
  first
  | exact _root_.solution J Jν O hJ hJν hconv L hL u v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
