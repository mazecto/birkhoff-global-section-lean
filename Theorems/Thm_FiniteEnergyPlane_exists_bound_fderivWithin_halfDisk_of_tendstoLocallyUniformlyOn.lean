import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Theorems.Thm_FiniteEnergyPlane_exists_blowup_points_within
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_comp_affine
import Theorems.Thm_JHolomorphic_tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
import Theorems.Thm_FiniteEnergyPlane_tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound
import Mathlib.Topology.Sequences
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

private theorem aprb_tendstoCInftyLocOn_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : JHolomorphic.TendstoCInftyLocOn F f O) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    JHolomorphic.TendstoCInftyLocOn (fun k => F (σ k)) f O := by
  intro K hK hc m
  have := h K hK hc m
  rw [Metric.tendstoUniformlyOn_iff] at this ⊢
  exact fun e he => hσ.eventually (this e he)

set_option maxHeartbeats 800000 in
private theorem exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn_aux {E : Type}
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
    ∀ r < 1, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ D, ‖z‖ ≤ r → ‖fderivWithin ℝ (u ν) D z‖ ≤ M := by
  intro D D₀ hu hhol hb hv hvO hlim r hr
  have hDu : UniqueDiffOn ℝ D := aprD_unique
  have hD₀D : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  have hD₀o : IsOpen D₀ := aprD0_open
  have hFcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  by_contra hcon
  push_neg at hcon
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently (fun j : ℕ => hcon ((j : ℝ) + 1))
  choose z hzD hzr hz using hφP
  have hCr : IsCompact (closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right hFcl
  obtain ⟨zs, hzs, ψ, hψ, hzlim⟩ := hCr.tendsto_subseq
    (fun j => (⟨mem_closedBall_zero_iff.2 (hzr j), (hzD j).2⟩ :
      z j ∈ closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
  have hzsD : zs ∈ D := ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hzs.1) hr, hzs.2⟩
  set ρ : ℝ := (1 - r) / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  set C : Set ℂ := closedBall (0 : ℂ) (r + ρ) ∩ {z : ℂ | 0 ≤ z.im} with hCdef
  have hCc : IsCompact C := (isCompact_closedBall _ _).inter_right hFcl
  have hCD : C ⊆ D := fun w hw =>
    ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw.1) (by rw [hρdef]; linarith), hw.2⟩
  set ν : ℕ → ℕ := fun j => φ (ψ j) with hνdef
  have hνmono : StrictMono ν := hφ.comp hψ
  have hνtend : Tendsto ν atTop atTop := hνmono.tendsto_atTop
  set y : ℕ → ℂ := fun j => z (ψ j) with hydef
  have hyC : ∀ j, closedBall (y j) ρ ∩ {z : ℂ | 0 ≤ z.im} ⊆ C := fun j w hw => by
    refine ⟨?_, hw.2⟩
    have h1 := hzr (ψ j)
    have h2 := mem_closedBall.1 hw.1
    rw [mem_closedBall_zero_iff]
    have h3 := norm_le_norm_add_norm_sub' w (y j)
    rw [dist_eq_norm] at h2
    linarith
  set g : ℕ → ℂ → ℝ := fun j w => ‖fderivWithin ℝ (u (ν j)) D w‖ with hgdef
  have hgcont : ∀ j, ContinuousOn (g j) (closedBall (y j) ρ ∩ {z : ℂ | 0 ≤ z.im}) := fun j =>
    ((hu (ν j)).continuousOn_fderivWithin hDu le_rfl).norm.mono fun w hw => hCD (hyC j hw)
  have hgy : ∀ j : ℕ, (j : ℝ) + 1 < g j (y j) := fun (j : ℕ) => by
    have := hz (ψ j)
    have hle : (j : ℝ) ≤ (ψ j : ℝ) := by exact_mod_cast hψ.id_le j
    exact lt_of_le_of_lt (by linarith) this
  have hblow : Tendsto (fun j => g j (y j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hgy j).le)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨ζ, ε, hε0, hεlim, hεg, hζy, hgpos, hζF, hsub, hle⟩ :=
    exists_blowup_points_within g (fun _ => {z : ℂ | 0 ≤ z.im}) y ρ hρ
      (fun _ => hFcl) (fun j => (hzD (ψ j)).2) hgcont (fun _ _ => norm_nonneg _)
      (fun j => lt_trans (by positivity) (hgy j)) hblow
  set R : ℕ → ℝ := fun j => g j (ζ j) with hRdef
  have hRpos : ∀ j, 0 < R j := hgpos
  have hζlim : Tendsto ζ atTop (𝓝 zs) := by
    have h1 : Tendsto (fun j => y j - ζ j) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hζy
    have h2 := hzlim.sub h1
    simp only [sub_zero] at h2
    refine h2.congr fun j => ?_
    simp [hydef]
  have hBC : ∀ j, closedBall (ζ j) (ε j) ∩ {z : ℂ | 0 ≤ z.im} ⊆ C := fun j w hw =>
    hyC j ⟨hsub j hw.1, hw.2⟩
  have hζD : ∀ j, ζ j ∈ D := fun j => hCD (hBC j ⟨mem_closedBall_self (hε0 j).le, hζF j⟩)
  have hunif : TendstoUniformlyOn u v atTop C :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hCc).1 (hlim.mono hCD)
  -- rescaled maps converge to a constant
  have hconst : ∀ (p : ℕ → ℂ → ℂ) (S : Set ℂ) (κ : ℕ → ℕ), Tendsto κ atTop atTop →
      (∀ k, ∀ x ∈ S, p k x ∈ closedBall (ζ (κ k)) (ε (κ k)) ∩ {z : ℂ | 0 ≤ z.im}) →
      TendstoUniformlyOn (fun k x => u (ν (κ k)) (p k x)) (fun _ => v zs) atTop S := by
    intro p S κ hκ hp
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    obtain ⟨δ₁, hδ₁, hδ₁v⟩ := Metric.continuousWithinAt_iff.1 (hv zs hzsD) (e / 2) (half_pos he)
    have e1 := (hνtend.comp hκ).eventually
      (Metric.tendstoUniformlyOn_iff.1 hunif (e / 2) (half_pos he))
    have e2 := ((hζlim.comp hκ).eventually (ball_mem_nhds zs (half_pos hδ₁)))
    have e3 := ((hεlim.comp hκ).eventually (gt_mem_nhds (half_pos hδ₁)))
    filter_upwards [e1, e2, e3] with k h1 h2 h3 x hx
    have hpx := hp k x hx
    have hpC := hBC _ hpx
    have a1 := h1 _ hpC
    have h4 := mem_closedBall.1 hpx.1
    have h5 := mem_ball.1 h2
    simp only [Function.comp_apply] at h3 h5 a1
    have a2 := hδ₁v (hCD hpC) (by
      have := dist_triangle (p k x) (ζ (κ k)) zs
      linarith)
    have := dist_triangle_left (v zs) (u (ν (κ k)) (p k x)) (v (p k x))
    linarith
  have hd1 : ∀ j, ∀ w ∈ D, DifferentiableWithinAt ℝ (u (ν j)) D w := fun j w hw =>
    (hu (ν j)).differentiableOn one_ne_zero w hw
  have hcd : ∀ (a : ℂ) (c : ℝ) (S : Set ℂ), ContDiffOn ℝ 1 (fun x : ℂ => a + (c : ℂ) * x) S :=
    fun a c S => (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have E1 : ∀ᶠ j in atTop, 3 < ε j * R j := hεg.eventually_gt_atTop 3
  have hRinv : ∀ j, 3 < ε j * R j → 3 * (R j)⁻¹ < ε j := fun j hj => by
    rw [← div_eq_mul_inv, div_lt_iff₀ (hRpos j)]; exact hj
  by_cases hcase : ∃ᶠ j in atTop, 1 ≤ (ζ j).im * R j
  · -- interior case
    obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_of_frequently_atTop (hcase.and_eventually E1)
    set p : ℕ → ℂ → ℂ := fun k x => ζ (κ k) + (((R (κ k))⁻¹ : ℝ) : ℂ) * x with hpdef
    have hp : ∀ k, ∀ x ∈ ball (0 : ℂ) 1, p k x ∈ closedBall (ζ (κ k)) (ε (κ k)) ∧
        0 < (p k x).im := by
      intro k x hx
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have hR := inv_pos.2 (hRpos (κ k))
      have h3 := hRinv _ (hκP k).2
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hR]
        nlinarith [norm_nonneg x]
      · have h1 : (R (κ k))⁻¹ ≤ (ζ (κ k)).im := by
          rw [inv_le_iff_one_le_mul₀ (hRpos _)]; exact (hκP k).1
        have h2 := (abs_le.1 (Complex.abs_im_le_norm x)).1
        simp only [hpdef, Complex.add_im, Complex.im_ofReal_mul]
        nlinarith
    have hpD₀ : ∀ k, ∀ x ∈ ball (0 : ℂ) 1, p k x ∈ D₀ := fun k x hx =>
      ⟨(hCD (hBC _ ⟨(hp k x hx).1, (hp k x hx).2.le⟩)).1, (hp k x hx).2⟩
    have hW := hconst p (ball 0 1) κ hκ.tendsto_atTop
      fun k x hx => ⟨(hp k x hx).1, (hp k x hx).2.le⟩
    obtain ⟨-, -, hT⟩ :=
      JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn J
        (fun k => Jν (ν (κ k))) O hJ (fun k => hJν _)
        (aprb_tendstoCInftyLocOn_comp Jν J O hconv _ (hνtend.comp hκ.tendsto_atTop)) (ball 0 1)
        isOpen_ball (fun k x => u (ν (κ k)) (p k x))
        (fun k => (hu _).comp (hcd _ _ _) fun x hx => hD₀D (hpD₀ k x hx))
        (fun k x hx => JHolomorphic.isJHolomorphicOn_comp_affine _ D₀ _ (hhol _) _ _ x (hpD₀ k x hx))
        (fun _ => v zs) continuousOn_const (fun _ _ => hvO hzsD) hW.tendstoLocallyUniformlyOn
    have h0 := hT.tendsto_at (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)
    have h1 : ∀ k, ‖fderiv ℝ (fun x => u (ν (κ k)) (p k x)) 0‖ = 1 := fun k => by
      rw [← fderivWithin_of_isOpen isOpen_ball (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)]
      rw [apr_fderivWithin_affine (u (ν (κ k))) (ζ (κ k)) _ (ball 0 1) D isOpen_ball.uniqueDiffOn 0
        (mem_ball_self one_pos) (fun x hx => hD₀D (hpD₀ k x hx))
        (hd1 _ _ (hD₀D (hpD₀ k 0 (mem_ball_self one_pos)))),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hRpos _)), mul_zero, add_zero]
      exact inv_mul_cancel₀ (hRpos _).ne'
    have h2 := h0.norm
    simp only [h1] at h2
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    simp at h3
  · -- boundary case
    have E2 : ∀ᶠ j in atTop, (ζ j).im * R j < 1 := by
      rw [not_frequently] at hcase
      exact hcase.mono fun j hj => not_le.1 hj
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hJ.1 (v zs) (hvO hzsD)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (E1.and E2)
    set p : ℕ → ℂ → ℂ := fun j x => ((ζ j).re : ℂ) + ((2 * (R j)⁻¹ : ℝ) : ℂ) * x with hpdef
    have hpim : ∀ j x, (p j x).im = 2 * (R j)⁻¹ * x.im := fun j x => by
      simp only [hpdef, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_add]
    have hp : ∀ j ≥ N₁, ∀ x ∈ D, p j x ∈ closedBall (ζ j) (ε j) ∩ {z : ℂ | 0 ≤ z.im} := by
      intro j hj x hx
      have hR := inv_pos.2 (hRpos j)
      have h3 := hRinv _ (hN₁ j hj).1
      have h4 : (ζ j).im < (R j)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (hRpos j)]; exact (hN₁ j hj).2
      refine ⟨?_, ?_⟩
      · have e1 : p j x - ζ j = ((2 * (R j)⁻¹ : ℝ) : ℂ) * x - ((ζ j).im : ℂ) * Complex.I := by
          have h := Complex.re_add_im (ζ j)
          simp only [hpdef]
          linear_combination h
        rw [mem_closedBall, dist_eq_norm, e1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_nonneg (hζF j)]
        nlinarith [hx.1, norm_nonneg x]
      · show 0 ≤ (p j x).im
        rw [hpim]
        exact mul_nonneg (by positivity) hx.2
    have hW₀ := hconst (fun k => p (k + N₁)) D (fun k => k + N₁) (tendsto_add_atTop_nat N₁)
      fun k x hx => hp _ (by omega) x hx
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hW₀ (δ / 2) (half_pos hδ))
    set κ : ℕ → ℕ := fun k => k + N₂ + N₁ with hκdef
    have hκ : Tendsto κ atTop atTop :=
      (tendsto_add_atTop_nat N₁).comp (tendsto_add_atTop_nat N₂)
    have hκN : ∀ k, κ k ≥ N₁ := fun k => by simp only [hκdef]; omega
    have hpD : ∀ k, MapsTo (p (κ k)) D D := fun k x hx => hCD (hBC _ (hp _ (hκN k) x hx))
    have hpD₀ : ∀ k, ∀ x ∈ D₀, p (κ k) x ∈ D₀ := fun k x hx =>
      ⟨(hpD k (hD₀D hx)).1, by
        rw [hpim]; exact mul_pos (mul_pos two_pos (inv_pos.2 (hRpos _))) hx.2⟩
    have hfd : ∀ k, ∀ x ∈ D, fderivWithin ℝ (fun x => u (ν (κ k)) (p (κ k) x)) D x =
        (2 * (R (κ k))⁻¹) • fderivWithin ℝ (u (ν (κ k))) D (p (κ k) x) := fun k x hx =>
      apr_fderivWithin_affine (u (ν (κ k))) _ _ D D hDu x hx (hpD k) (hd1 _ _ (hpD k hx))
    have h2R : ∀ j, 0 < 2 * (R j)⁻¹ := fun j => mul_pos two_pos (inv_pos.2 (hRpos j))
    obtain ⟨-, hT⟩ := tendstoUniformlyOn_iteratedFDerivWithin_halfDisk_of_bound J
      (fun k => Jν (ν (κ k))) O (closedBall (v zs) (δ / 2)) hJ (fun k => hJν _)
      (aprb_tendstoCInftyLocOn_comp Jν J O hconv _ (hνtend.comp hκ)) L hL
      (by haveI := FiniteDimensional.proper ℝ E; exact isCompact_closedBall _ _)
      ((closedBall_subset_ball (by linarith)).trans hδO)
      (fun k x => u (ν (κ k)) (p (κ k) x)) (fun _ => v zs)
      (fun k => (hu _).comp (hcd _ _ _) (hpD k))
      (fun k x hx => JHolomorphic.isJHolomorphicOn_comp_affine _ D₀ _ (hhol _) _ _ x (hpD₀ k x hx))
      (fun k x hx => by
        have := hN₂ (k + N₂) (by omega) x hx
        rw [mem_closedBall, dist_comm]; exact this.le)
      (fun k x hx hx0 => hb _ _ (hpD k hx) (by rw [hpim, hx0, mul_zero]))
      ⟨4, fun k x hx => by
        rw [← fderivWithin_of_mem_nhds (aprD0_nhds hx), hfd k x (hD₀D hx), norm_smul,
          Real.norm_eq_abs, abs_of_pos (h2R _)]
        have h := hle (κ k) _ (hp _ (hκN k) x (hD₀D hx))
        have hR := hRpos (κ k)
        calc 2 * (R (κ k))⁻¹ * ‖fderivWithin ℝ (u (ν (κ k))) D (p (κ k) x)‖
            ≤ 2 * (R (κ k))⁻¹ * (2 * R (κ k)) := mul_le_mul_of_nonneg_left h (h2R _).le
          _ = 4 := by field_simp; norm_num⟩
      (fun x hx => (hW₀.tendsto_at hx).comp (tendsto_add_atTop_nat N₂))
    have hK : IsCompact (closedBall (0 : ℂ) (1 / 2) ∩ {z : ℂ | 0 ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right hFcl
    have hKD : closedBall (0 : ℂ) (1 / 2) ∩ {z : ℂ | 0 ≤ z.im} ⊆ D := fun x hx =>
      ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.1) (by norm_num), hx.2⟩
    obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 (hT _ hKD hK 1) 1 one_pos).exists
    set q : ℂ := ((((ζ (κ k)).im * R (κ k) / 2 : ℝ)) : ℂ) * Complex.I with hqdef
    have hRk := hRpos (κ k)
    have hqn : ‖q‖ = (ζ (κ k)).im * R (κ k) / 2 := by
      rw [hqdef, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by have := hζF (κ k); simp only [mem_setOf_eq] at this; positivity)]
    have hqK : q ∈ closedBall (0 : ℂ) (1 / 2) ∩ {z : ℂ | 0 ≤ z.im} := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hqn]
        have := (hN₁ _ (hκN k)).2
        linarith
      · have := hζF (κ k)
        simp only [mem_setOf_eq] at this ⊢
        rw [hqdef, Complex.im_ofReal_mul, Complex.I_im, mul_one]
        positivity
    have hpq : p (κ k) q = ζ (κ k) := by
      have hR' : ((R (κ k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hRk.ne'
      conv_rhs => rw [← Complex.re_add_im (ζ (κ k))]
      simp only [hpdef, hqdef]
      push_cast
      field_simp
    have h1 := hk q hqK
    rw [iteratedFDerivWithin_const_of_ne one_ne_zero, Pi.zero_apply, dist_zero_left,
      norm_iteratedFDerivWithin_one _ (hDu q (hKD hqK)), hfd k q (hKD hqK), hpq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (h2R _)] at h1
    have h2 : 2 * (R (κ k))⁻¹ * ‖fderivWithin ℝ (u (ν (κ k))) D (ζ (κ k))‖ = 2 := by
      show 2 * (R (κ k))⁻¹ * R (κ k) = 2
      field_simp
    rw [h2] at h1
    norm_num at h1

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
    ∀ r < 1, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ D, ‖z‖ ≤ r → ‖fderivWithin ℝ (u ν) D z‖ ≤ M :=
  exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn_aux J Jν O hJ hJν hconv L hL u v

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic half-disks gives `C¹` bounds up to the boundary. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional space
`E`, and `L ⊆ E` a linear subspace with `E = L ⊕ J(x) L` for every `x ∈ O ∩ L`. Put
`D⁺ = {|z| < 1, Im z ≥ 0}`. Let `u_ν` be `C¹` on `D⁺`, `J_ν`-holomorphic in its interior, with `u_ν(z) ∈ L` for
real `z`. If `u_ν → v` locally uniformly on `D⁺`, where `v` is continuous with values in `O`, then for every
`r < 1` the derivatives of `u_ν` within `D⁺` are bounded on `{|z| ≤ r, Im z ≥ 0}` uniformly for all large
`ν`. No energy bound is assumed. -/
theorem exists_bound_fderivWithin_halfDisk_of_tendstoLocallyUniformlyOn {E : Type}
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
    ∀ r < 1, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ D, ‖z‖ ≤ r → ‖fderivWithin ℝ (u ν) D z‖ ≤ M := by
  first
  | exact _root_.solution J Jν O hJ hJν hconv L hL u v
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
