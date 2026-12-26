import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_comp_affine
import Theorems.Thm_JHolomorphic_exists_bound_fderiv_of_tendstoLocallyUniformlyOn
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section




set_option autoImplicit false

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

private theorem midc_hasFDerivAt_affine (a : ℂ) (c : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun ζ : ℂ => a + (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have e : (fun ζ : ℂ => (c : ℂ) * ζ) = fun ζ => c • ζ := by
      funext w; simp [Complex.real_smul]
    rw [e]
    exact (hasFDerivAt_id ζ).const_smul c
  simpa using h1.const_add a

private theorem midc_fderiv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (a : ℂ) (c : ℝ) (ζ : ℂ) (hf : DifferentiableAt ℝ f (a + (c : ℂ) * ζ)) :
    fderiv ℝ (fun ζ => f (a + (c : ℂ) * ζ)) ζ = c • fderiv ℝ f (a + (c : ℂ) * ζ) := by
  have h := hf.hasFDerivAt.comp ζ (midc_hasFDerivAt_affine a c ζ)
  rw [show (fun ζ => f (a + (c : ℂ) * ζ)) = f ∘ (fun ζ => a + (c : ℂ) * ζ) from rfl, h.fderiv]
  ext v
  simp

private theorem midc_tendstoCInftyLocOn_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : TendstoCInftyLocOn F f O) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    TendstoCInftyLocOn (fun k => F (σ k)) f O := by
  intro K hK hc m
  have := h K hK hc m
  rw [Metric.tendstoUniformlyOn_iff] at this ⊢
  exact fun e he => hσ.eventually (this e he)

private theorem midc_tendsto_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : TendstoCInftyLocOn F f O) (x : X) (hx : x ∈ O) :
    Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
  have h0 := (h {x} (singleton_subset_iff.2 hx) isCompact_singleton 0).tendsto_at (mem_singleton x)
  have hc := (continuousMultilinearCurryFin0 ℝ X Y).continuous
  simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using (hc.tendsto _).comp h0

private theorem midc_tendstoUniformlyOn_of_subseq {X Y : Type*} [PseudoMetricSpace Y] (F : ℕ → X → Y)
    (f : X → Y) (S : Set X)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ σ₂ : ℕ → ℕ, StrictMono σ₂ ∧
      TendstoUniformlyOn (fun k => F (σ (σ₂ k))) f atTop S) :
    TendstoUniformlyOn F f atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨σ, hσ, hσP⟩ := Filter.extraction_of_frequently_atTop hne
  obtain ⟨σ₂, -, hT⟩ := h σ hσ
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.1 hT) e he).exists
  exact hσP (σ₂ k) hk

private theorem midc_isJHolomorphicOn_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (S : Set ℂ) (hS : IsOpen S) (f g : ℂ → E) (hf : IsJHolomorphicOn J S f)
    (hfg : EqOn f g S) : IsJHolomorphicOn J S g := by
  intro z hz
  have hev : f =ᶠ[𝓝 z] g := Filter.eventually_of_mem (hS.mem_nhds hz) hfg
  obtain ⟨hd, hdb⟩ := hf z hz
  refine ⟨hd.congr_of_eventuallyEq hev.symm, ?_⟩
  unfold dbarJ at hdb ⊢
  rw [← hev.fderiv_eq, ← hfg hz]
  exact hdb

private theorem midc_fderiv_eq_curry {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (x : X) :
    fderiv ℝ f x = continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 f x) := by
  ext v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rfl

private theorem tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn_aux {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O)
    (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ)
    (hU : IsOpen U) (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U)
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν)) (v : ℂ → E) (hv : ContinuousOn v U)
    (hvO : MapsTo v U O) (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ ∞ v U ∧ IsJHolomorphicOn J U v ∧
      TendstoLocallyUniformlyOn (fun ν => fderiv ℝ (u ν)) (fderiv ℝ v) atTop U := by
  have hO : IsOpen O := hJ.1
  have hloc : ∀ z₀ ∈ U, ∃ r > 0, ContDiffOn ℝ ∞ v (ball z₀ r) ∧
      IsJHolomorphicOn J (ball z₀ r) v ∧
      TendstoUniformlyOn (fun ν => fderiv ℝ (u ν)) (fderiv ℝ v) atTop (ball z₀ r) := by
    intro z₀ hz₀
    obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
    set c : ℝ := r' / 2 with hcdef
    have hc : 0 < c := by positivity
    set C : Set ℂ := closedBall z₀ c with hCdef
    have hCU : C ⊆ U := fun w hw => hball (by
      rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.1 hw) (by linarith))
    have hCc : IsCompact C := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := exists_bound_fderiv_of_tendstoLocallyUniformlyOn J Jν O hJ hJν hconv U hU u
      hu hhol v hv hvO hlim C hCU hCc
    have hvC : IsCompact (v '' C) := hCc.image_of_continuousOn (hv.mono hCU)
    obtain ⟨δ, hδ, hδO⟩ := hvC.exists_cthickening_subset_open hO
      (by rintro _ ⟨w, hw, rfl⟩; exact hvO (hCU hw))
    have hK₀ : IsCompact (cthickening δ (v '' C)) := hvC.cthickening
    have hunif : TendstoUniformlyOn u v atTop C :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim C hCU hCc
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hM.and (Metric.tendstoUniformlyOn_iff.1 hunif δ hδ))
    have hpt : ∀ ζ ∈ ball (0 : ℂ) 1, z₀ + (c : ℂ) * ζ ∈ C := fun ζ hζ => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc]
      rw [mem_ball, dist_zero_right] at hζ
      nlinarith [norm_nonneg ζ]
    set Vt : ℂ → E := fun ζ => v (z₀ + (c : ℂ) * ζ) with hVtdef
    set W : ℕ → ℂ → E := fun ν ζ => u ν (z₀ + (c : ℂ) * ζ) with hWdef
    have hdiff : ∀ ν, ∀ w ∈ U, DifferentiableAt ℝ (u ν) w := fun ν w hw =>
      ((hu ν).differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)
    have key : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ σ₂ : ℕ → ℕ, StrictMono σ₂ ∧
        ContDiffOn ℝ ∞ Vt (ball 0 1) ∧ IsJHolomorphicOn J (ball 0 1) Vt ∧
        TendstoCInftyLocOn (fun k => W (σ (σ₂ k))) Vt (ball 0 1) := by
      intro σ hσ
      set τ : ℕ → ℕ := fun k => σ (k + N) with hτdef
      have hτN : ∀ k, N ≤ τ k := fun k => le_trans (Nat.le_add_left N k) (hσ.id_le (k + N))
      have hτtend : Tendsto τ atTop atTop :=
        hσ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
      have hWs : ∀ k, ContDiffOn ℝ 1 (W (τ k)) (ball 0 1) := fun k =>
        (hu (τ k)).comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn)
          (fun ζ hζ => hCU (hpt ζ hζ))
      have hWh : ∀ k, IsJHolomorphicOn (Jν (τ k)) (ball 0 1) (W (τ k)) := fun k ζ hζ =>
        isJHolomorphicOn_comp_affine (Jν (τ k)) U (u (τ k)) (hhol _) z₀ c ζ (hCU (hpt ζ hζ))
      have hWm : ∀ k, MapsTo (W (τ k)) (ball 0 1) (cthickening δ (v '' C)) := fun k ζ hζ => by
        have hd := (hN (τ k) (hτN k)).2 _ (hpt ζ hζ)
        exact mem_cthickening_of_dist_le _ _ δ _ ⟨_, hpt ζ hζ, rfl⟩
          (by rw [dist_comm]; exact hd.le)
      have hWC : ∀ k, ∀ ζ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (W (τ k)) ζ‖ ≤ c * M := fun k ζ hζ => by
        rw [show W (τ k) = fun ζ => u (τ k) (z₀ + (c : ℂ) * ζ) from rfl,
          midc_fderiv_affine _ _ _ _ (hdiff _ _ (hCU (hpt ζ hζ))), norm_smul, Real.norm_eq_abs,
          abs_of_pos hc]
        exact mul_le_mul_of_nonneg_left ((hN (τ k) (hτN k)).1 _ (hpt ζ hζ)) hc.le
      obtain ⟨φ₂, hφ₂, V, hVs, hVh, -, hVc⟩ := exists_subseq_tendstoCInftyLocOn J
        (fun k => Jν (τ k)) O (cthickening δ (v '' C)) hJ (fun k => hJν _)
        (midc_tendstoCInftyLocOn_comp Jν J O hconv τ hτtend) hK₀ hδO (fun k => W (τ k)) hWs hWh
        hWm (c * M) hWC
      have hVeq : EqOn V Vt (ball 0 1) := fun ζ hζ => by
        have h1 := midc_tendsto_apply _ V _ hVc ζ hζ
        have h2 : Tendsto (fun k => W (τ (φ₂ k)) ζ) atTop (𝓝 (Vt ζ)) :=
          (hlim.tendsto_at (hCU (hpt ζ hζ))).comp (hτtend.comp hφ₂.tendsto_atTop)
        exact tendsto_nhds_unique h1 h2
      refine ⟨fun k => φ₂ k + N, fun a b hab => by simp only; have := hφ₂ hab; omega,
        hVs.congr (fun ζ hζ => (hVeq hζ).symm),
        midc_isJHolomorphicOn_congr J _ isOpen_ball V Vt hVh hVeq, ?_⟩
      intro K hK hKc m
      have hT := hVc K hK hKc m
      refine hT.congr_right fun x hx => ?_
      have hev : V =ᶠ[𝓝 x] Vt := Filter.eventually_of_mem (isOpen_ball.mem_nhds (hK hx)) hVeq
      exact (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev m).eq_of_nhds
    obtain ⟨-, -, hVts, hVth, -⟩ := key id strictMono_id
    -- `v` and `u ν` in terms of the rescaled maps
    set a : ℂ := -((((c)⁻¹ : ℝ) : ℂ) * z₀) with hadef
    have hinv : ∀ w : ℂ, z₀ + (c : ℂ) * (a + (((c)⁻¹ : ℝ) : ℂ) * w) = w := fun w => by
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [hadef]; push_cast; field_simp; ring
    have hvW : v = fun w => Vt (a + (((c)⁻¹ : ℝ) : ℂ) * w) := by
      funext w; simp only [hVtdef, hinv]
    have huW : ∀ ν, u ν = fun w => W ν (a + (((c)⁻¹ : ℝ) : ℂ) * w) := fun ν => by
      funext w; simp only [hWdef, hinv]
    have haff : ∀ w, ‖a + (((c)⁻¹ : ℝ) : ℂ) * w‖ = c⁻¹ * ‖w - z₀‖ := fun w => by
      have : a + (((c)⁻¹ : ℝ) : ℂ) * w = (((c)⁻¹ : ℝ) : ℂ) * (w - z₀) := by rw [hadef]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    have haffB : ∀ w ∈ ball z₀ c, a + (((c)⁻¹ : ℝ) : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_ball, dist_zero_right, haff]
      rw [mem_ball, dist_eq_norm] at hw
      rw [inv_mul_lt_iff₀ hc]; linarith
    have haffH : ∀ w ∈ ball z₀ (c / 2), a + (((c)⁻¹ : ℝ) : ℂ) * w ∈ closedBall (0 : ℂ) (1 / 2) :=
      fun w hw => by
        rw [mem_closedBall, dist_zero_right, haff]
        rw [mem_ball, dist_eq_norm] at hw
        rw [inv_mul_le_iff₀ hc]; linarith
    refine ⟨c / 2, by positivity, ?_, ?_, ?_⟩
    · rw [hvW]
      exact (hVts.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn)
        (fun w hw => haffB w (ball_subset_ball (by linarith) hw)))
    · rw [hvW]
      intro w hw
      exact isJHolomorphicOn_comp_affine J (ball 0 1) Vt hVth a c⁻¹ w
        (haffB w (ball_subset_ball (by linarith) hw))
    · have hVtd : ∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ Vt ζ := fun ζ hζ =>
        (hVts.differentiableOn (by simp) ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)
      have hWd : ∀ ν, ∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (W ν) ζ := fun ν ζ hζ => by
        have h := (hdiff ν _ (hCU (hpt ζ hζ))).hasFDerivAt.comp ζ (midc_hasFDerivAt_affine z₀ c ζ)
        exact h.differentiableAt
      refine midc_tendstoUniformlyOn_of_subseq _ _ _ fun σ hσ => ?_
      obtain ⟨σ₂, hσ₂, -, -, hconvW⟩ := key σ hσ
      refine ⟨σ₂, hσ₂, ?_⟩
      have hT1 := hconvW (closedBall 0 (1 / 2)) (closedBall_subset_ball (by norm_num))
        (isCompact_closedBall _ _) 1
      have hT2 := (continuousMultilinearCurryFin1 ℝ ℂ E).isometry.uniformContinuous.comp_tendstoUniformlyOn
        hT1
      rw [Metric.tendstoUniformlyOn_iff] at hT2 ⊢
      intro e he
      filter_upwards [hT2 (c * e) (by positivity)] with k hk w hw
      have hζ := haffH w hw
      have hζ1 : a + (((c)⁻¹ : ℝ) : ℂ) * w ∈ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (by norm_num) hζ
      have hk' := hk _ hζ
      simp only [Function.comp_apply, ← midc_fderiv_eq_curry] at hk'
      rw [huW (σ (σ₂ k)), hvW, midc_fderiv_affine _ _ _ _ (hVtd _ hζ1),
        midc_fderiv_affine _ _ _ _ (hWd _ _ hζ1), dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
      rw [dist_eq_norm] at hk'
      rw [inv_mul_lt_iff₀ hc]
      exact hk'
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun z hz => ?_,
    tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_⟩
  · obtain ⟨r, hr, hs, -, -⟩ := hloc x hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hs.mono inter_subset_right⟩
  · obtain ⟨r, hr, -, hh, -⟩ := hloc z hz
    exact hh z (mem_ball_self hr)
  · obtain ⟨r, hr, -, -, hT⟩ := hloc x hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hT⟩

end JHolomorphic

open JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O)
    (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ)
    (hU : IsOpen U) (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U)
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν)) (v : ℂ → E) (hv : ContinuousOn v U)
    (hvO : MapsTo v U O) (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ ∞ v U ∧ IsJHolomorphicOn J U v ∧
      TendstoLocallyUniformlyOn (fun ν => fderiv ℝ (u ν)) (fderiv ℝ v) atTop U :=
  tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn_aux J Jν O hJ hJν hconv U hU u hu hhol v hv hvO hlim

end

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic maps is locally uniform `C¹` convergence. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional
space `E`, `U ⊆ ℂ` open, and `u_ν` `C¹` maps that are `J_ν`-holomorphic on `U`. If `u_ν → v` locally
uniformly on `U`, where `v` is continuous with values in `O`, then `v` is smooth and `J`-holomorphic on
`U`, and `Du_ν → Dv` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E)
    (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : IsAlmostComplexOn J O)
    (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O) (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ)
    (hU : IsOpen U) (u : ℕ → ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U)
    (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν)) (v : ℂ → E) (hv : ContinuousOn v U)
    (hvO : MapsTo v U O) (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ ∞ v U ∧ IsJHolomorphicOn J U v ∧
      TendstoLocallyUniformlyOn (fun ν => fderiv ℝ (u ν)) (fderiv ℝ v) atTop U := by
  first
  | exact _root_.solution J Jν O hJ hJν hconv U hU u hu hhol v hv hvO hlim
  | (apply _root_.solution <;> assumption)

end JHolomorphic
