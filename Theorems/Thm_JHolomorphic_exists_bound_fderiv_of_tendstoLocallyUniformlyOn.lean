import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn
import Theorems.Thm_JHolomorphic_isJHolomorphicOn_comp_affine
import Theorems.Thm_FiniteEnergyPlane_exists_blowup_points_within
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

private theorem midg_hasFDerivAt_affine (a : ℂ) (c : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun ζ : ℂ => a + (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ℂ => (c : ℂ) * ζ) (c • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have e : (fun ζ : ℂ => (c : ℂ) * ζ) = fun ζ => c • ζ := by
      funext w; simp [Complex.real_smul]
    rw [e]
    exact (hasFDerivAt_id ζ).const_smul c
  simpa using h1.const_add a

private theorem midg_fderiv_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (a : ℂ) (c : ℝ) (ζ : ℂ) (hf : DifferentiableAt ℝ f (a + (c : ℂ) * ζ)) :
    fderiv ℝ (fun ζ => f (a + (c : ℂ) * ζ)) ζ = c • fderiv ℝ f (a + (c : ℂ) * ζ) := by
  have h := hf.hasFDerivAt.comp ζ (midg_hasFDerivAt_affine a c ζ)
  rw [show (fun ζ => f (a + (c : ℂ) * ζ)) = f ∘ (fun ζ => a + (c : ℂ) * ζ) from rfl, h.fderiv]
  ext v
  simp

private theorem midg_tendstoCInftyLocOn_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : TendstoCInftyLocOn F f O) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    TendstoCInftyLocOn (fun k => F (σ k)) f O := by
  intro K hK hc m
  have := h K hK hc m
  rw [Metric.tendstoUniformlyOn_iff] at this ⊢
  exact fun e he => hσ.eventually (this e he)

private theorem midg_tendsto_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : TendstoCInftyLocOn F f O) (x : X) (hx : x ∈ O) :
    Tendsto (fun k => F k x) atTop (𝓝 (f x)) := by
  have h0 := (h {x} (singleton_subset_iff.2 hx) isCompact_singleton 0).tendsto_at (mem_singleton x)
  have hc := (continuousMultilinearCurryFin0 ℝ X Y).continuous
  simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using (hc.tendsto _).comp h0

private theorem midg_norm_fderiv_tendsto {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℕ → X → Y) (f : X → Y) (O : Set X)
    (h : TendstoCInftyLocOn F f O) (x : X) (hx : x ∈ O) :
    Tendsto (fun k => ‖fderiv ℝ (F k) x‖) atTop (𝓝 ‖fderiv ℝ f x‖) := by
  have h1 := (h {x} (singleton_subset_iff.2 hx) isCompact_singleton 1).tendsto_at (mem_singleton x)
  simpa [norm_iteratedFDeriv_one, Function.comp_def] using (continuous_norm.tendsto _).comp h1

private theorem exists_bound_fderiv_of_tendstoLocallyUniformlyOn_aux {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O : Set E) (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U) (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν))
    (v : ℂ → E) (hv : ContinuousOn v U) (hvO : MapsTo v U O)
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ K, ‖fderiv ℝ (u ν) z‖ ≤ M := by
  intro K hKU hK
  by_contra hcon
  push_neg at hcon
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently (fun j : ℕ => hcon ((j : ℝ) + 1))
  choose z hzK hz using hφP
  obtain ⟨zs, hzsK, ψ, hψ, hzlim⟩ := hK.tendsto_subseq hzK
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hU zs (hKU hzsK)
  set ρ : ℝ := ρ' / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  set C : Set ℂ := closedBall zs (2 * ρ) with hCdef
  have hCU : C ⊆ U := fun w hw => hball (by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.1 hw) (by linarith))
  have hCc : IsCompact C := isCompact_closedBall _ _
  obtain ⟨N₀, hN₀⟩ : ∃ N, ∀ j ≥ N, dist (z (ψ j)) zs < ρ := by
    have := (Metric.tendsto_atTop.1 hzlim) ρ hρ
    simpa using this
  set ν : ℕ → ℕ := fun j => φ (ψ (j + N₀)) with hνdef
  have hνmono : StrictMono ν := fun a b hab => hφ (hψ (by omega))
  have hνtend : Tendsto ν atTop atTop := hνmono.tendsto_atTop
  set y : ℕ → ℂ := fun j => z (ψ (j + N₀)) with hydef
  have hyC : ∀ j, closedBall (y j) ρ ⊆ C := fun j w hw => by
    have h1 := hN₀ (j + N₀) (by omega)
    rw [mem_closedBall] at hw ⊢
    calc dist w zs ≤ dist w (y j) + dist (y j) zs := dist_triangle _ _ _
      _ ≤ ρ + ρ := add_le_add hw h1.le
      _ = 2 * ρ := by ring
  set g : ℕ → ℂ → ℝ := fun j w => ‖fderiv ℝ (u (ν j)) w‖ with hgdef
  have hgcont : ∀ j, ContinuousOn (g j) (closedBall (y j) ρ ∩ univ) := fun j =>
    ((hu (ν j)).continuousOn_fderiv_of_isOpen hU le_rfl).norm.mono
      (fun w hw => hCU (hyC j hw.1))
  have hgy : ∀ j : ℕ, (j : ℝ) + 1 < g j (y j) := fun (j : ℕ) => by
    have := hz (ψ (j + N₀))
    have hle : (j : ℝ) ≤ (ψ (j + N₀) : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right j N₀) (hψ.id_le (j + N₀))
    exact lt_of_le_of_lt (by linarith) this
  have hpos : ∀ j : ℕ, 0 < g j (y j) := fun (j : ℕ) => lt_trans (by positivity) (hgy j)
  have hblow : Tendsto (fun j => g j (y j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hgy j).le)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨ζ, ε, hε0, hεlim, hεg, -, hgpos, -, hsub, hle⟩ :=
    FiniteEnergyPlane.exists_blowup_points_within g (fun _ => univ) y ρ hρ
      (fun _ => isClosed_univ) (fun _ => trivial) hgcont (fun _ _ => norm_nonneg _) hpos hblow
  set R : ℕ → ℝ := fun j => g j (ζ j) with hRdef
  have hO : IsOpen O := hJ.1
  have hvC : IsCompact (v '' C) := hCc.image_of_continuousOn (hv.mono hCU)
  obtain ⟨δ, hδ, hδO⟩ := hvC.exists_cthickening_subset_open hO
    (by rintro _ ⟨w, hw, rfl⟩; exact hvO (hCU hw))
  have hK₀ : IsCompact (cthickening δ (v '' C)) := hvC.cthickening
  have hunif : TendstoUniformlyOn u v atTop C :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim C hCU hCc
  have hunifν : TendstoUniformlyOn (fun j => u (ν j)) v atTop C := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    exact fun e he => hνtend.eventually (hunif e he)
  have hvuc : UniformContinuousOn v C := hCc.uniformContinuousOn_of_continuous (hv.mono hCU)
  have E1 : ∀ᶠ j in atTop, 1 < ε j * R j := hεg.eventually_gt_atTop 1
  have E2 : ∀ᶠ j in atTop, ∀ w ∈ C, dist (v w) (u (ν j) w) < δ :=
    Metric.tendstoUniformlyOn_iff.1 hunifν δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (E1.and E2)
  have hRpos : ∀ j, 0 < R j := hgpos
  have hRinv : ∀ j ≥ N, (R j)⁻¹ < ε j := fun j hj => by
    have h1 := (hN j hj).1
    have hR := hRpos j
    rw [inv_lt_iff_one_lt_mul₀ hR]
    linarith [mul_comm (ε j) (R j)]
  have hpt : ∀ j ≥ N, ∀ ζ' ∈ ball (0 : ℂ) 1,
      ζ j + (((R j)⁻¹ : ℝ) : ℂ) * ζ' ∈ closedBall (ζ j) (ε j) := fun j hj ζ' hζ' => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hRpos j))]
    rw [mem_ball, dist_zero_right] at hζ'
    calc (R j)⁻¹ * ‖ζ'‖ ≤ (R j)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hζ'.le (inv_pos.2 (hRpos j)).le
      _ ≤ ε j := by rw [mul_one]; exact (hRinv j hj).le
  have hptC : ∀ j ≥ N, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ j + (((R j)⁻¹ : ℝ) : ℂ) * ζ' ∈ C :=
    fun j hj ζ' hζ' => hyC j (hsub j (hpt j hj ζ' hζ'))
  have hζC : ∀ j, ζ j ∈ C := fun j => hyC j (hsub j (mem_closedBall_self (hε0 j).le))
  set W : ℕ → ℂ → E := fun k ζ' => u (ν (k + N)) (ζ (k + N) + (((R (k + N))⁻¹ : ℝ) : ℂ) * ζ')
    with hWdef
  have hdiff : ∀ j, ∀ w ∈ U, DifferentiableAt ℝ (u (ν j)) w := fun j w hw =>
    ((hu (ν j)).differentiableOn one_ne_zero w hw).differentiableAt (hU.mem_nhds hw)
  have hWsmooth : ∀ k, ContDiffOn ℝ 1 (W k) (ball 0 1) := fun k =>
    (hu (ν (k + N))).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn)
      (fun ζ' hζ' => hCU (hptC (k + N) (by omega) ζ' hζ'))
  have hWhol : ∀ k, IsJHolomorphicOn (Jν (ν (k + N))) (ball 0 1) (W k) := fun k ζ' hζ' =>
    isJHolomorphicOn_comp_affine (Jν (ν (k + N))) U (u (ν (k + N))) (hhol _) (ζ (k + N))
      (R (k + N))⁻¹ ζ' (hCU (hptC (k + N) (by omega) ζ' hζ'))
  have hWmaps : ∀ k, MapsTo (W k) (ball 0 1) (cthickening δ (v '' C)) := fun k ζ' hζ' => by
    have hp := hptC (k + N) (by omega) ζ' hζ'
    have hd := (hN (k + N) (by omega)).2 _ hp
    exact mem_cthickening_of_dist_le _ _ δ _ ⟨_, hp, rfl⟩ (by rw [dist_comm]; exact hd.le)
  have hWfd : ∀ k, ∀ ζ' ∈ ball (0 : ℂ) 1, fderiv ℝ (W k) ζ' =
      (R (k + N))⁻¹ • fderiv ℝ (u (ν (k + N))) (ζ (k + N) + (((R (k + N))⁻¹ : ℝ) : ℂ) * ζ') :=
    fun k ζ' hζ' => midg_fderiv_affine _ _ _ _ (hdiff _ _ (hCU (hptC (k + N) (by omega) ζ' hζ')))
  have hWC : ∀ k, ∀ ζ' ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (W k) ζ'‖ ≤ 2 := fun k ζ' hζ' => by
    rw [hWfd k ζ' hζ', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hRpos _))]
    have h2 := hle (k + N) _ ⟨hpt (k + N) (by omega) ζ' hζ', trivial⟩
    have hR := hRpos (k + N)
    calc (R (k + N))⁻¹ * ‖fderiv ℝ (u (ν (k + N))) _‖ ≤ (R (k + N))⁻¹ * (2 * R (k + N)) :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.2 hR).le
      _ = 2 := by field_simp
  have hW0 : ∀ k, ‖fderiv ℝ (W k) 0‖ = 1 := fun k => by
    rw [hWfd k 0 (mem_ball_self one_pos), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hRpos _)), mul_zero, add_zero]
    exact inv_mul_cancel₀ (hRpos _).ne'
  obtain ⟨φ₂, hφ₂, V, -, -, -, hVconv⟩ := exists_subseq_tendstoCInftyLocOn J
    (fun k => Jν (ν (k + N))) O (cthickening δ (v '' C)) hJ (fun k => hJν _)
    (midg_tendstoCInftyLocOn_comp Jν J O hconv _
      (hνtend.comp (tendsto_add_atTop_nat N))) hK₀ hδO W hWsmooth hWhol hWmaps 2 hWC
  -- the limit has unit derivative at 0
  have hV1 : ‖fderiv ℝ V 0‖ = 1 := by
    have h := midg_norm_fderiv_tendsto _ V _ hVconv 0 (mem_ball_self one_pos)
    simp only [hW0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- the limit is constant
  have hosc : ∀ ζ' ∈ ball (0 : ℂ) 1, Tendsto (fun j =>
      dist (u (ν j) (ζ j + (((R j)⁻¹ : ℝ) : ℂ) * ζ')) (u (ν j) (ζ j))) atTop (𝓝 0) := by
    intro ζ' hζ'
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨δ₁, hδ₁, hδ₁v⟩ := Metric.uniformContinuousOn_iff.1 hvuc (e / 3) (by positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hunifν (e / 3) (by positivity))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hεlim) δ₁ hδ₁)
    refine ⟨max N (max N₁ N₂), fun j hj => ?_⟩
    have hjN : j ≥ N := le_trans (le_max_left _ _) hj
    have hjN₁ : j ≥ N₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
    have hjN₂ : j ≥ N₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
    set p := ζ j + (((R j)⁻¹ : ℝ) : ℂ) * ζ'
    have hp := hptC j hjN ζ' hζ'
    have hpd : dist p (ζ j) < δ₁ := by
      have h1 := mem_closedBall.1 (hpt j hjN ζ' hζ')
      have h2 := hN₂ j hjN₂
      rw [Real.dist_eq, sub_zero, abs_of_pos (hε0 j)] at h2
      linarith
    have a1 := hN₁ j hjN₁ p hp
    have a2 := hδ₁v p hp (ζ j) (hζC j) hpd
    have a3 := hN₁ j hjN₁ (ζ j) (hζC j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    calc dist (u (ν j) p) (u (ν j) (ζ j))
        ≤ dist (u (ν j) p) (v p) + dist (v p) (v (ζ j)) + dist (v (ζ j)) (u (ν j) (ζ j)) :=
          dist_triangle4 _ _ _ _
      _ < e / 3 + e / 3 + e / 3 := by
          rw [dist_comm (u (ν j) p)]
          linarith
      _ = e := by ring
  have hconst : ∀ ζ' ∈ ball (0 : ℂ) 1, V ζ' = V 0 := by
    intro ζ' hζ'
    have h1 := midg_tendsto_apply _ V _ hVconv ζ' hζ'
    have h0 := midg_tendsto_apply _ V _ hVconv 0 (mem_ball_self one_pos)
    have hσ : Tendsto (fun k => φ₂ k + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφ₂.tendsto_atTop
    have hd := (hosc ζ' hζ').comp hσ
    have hd' : Tendsto (fun k => dist (W (φ₂ k) ζ') (W (φ₂ k) 0)) atTop (𝓝 0) := by
      refine hd.congr fun k => ?_
      simp only [Function.comp_apply, hWdef, mul_zero, add_zero]
    have := tendsto_nhds_unique (h1.dist h0) hd'
    exact dist_eq_zero.1 this
  have hfd0 : fderiv ℝ V 0 = 0 := by
    have hev : V =ᶠ[𝓝 0] fun _ => V 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) hconst
    rw [hev.fderiv_eq, fderiv_const_apply]
  rw [hfd0, norm_zero] at hV1
  exact zero_ne_one hV1

end JHolomorphic

open JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O : Set E) (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U) (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν))
    (v : ℂ → E) (hv : ContinuousOn v U) (hvO : MapsTo v U O)
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ K, ‖fderiv ℝ (u ν) z‖ ≤ M :=
  exists_bound_fderiv_of_tendstoLocallyUniformlyOn_aux J Jν O hJ hJν hconv U hU u hu hhol v hv hvO hlim

end

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Locally uniform convergence of pseudoholomorphic maps gives locally uniform `C¹` bounds. Let
`J_ν → J` in `C^∞_loc` be smooth almost complex structures on an open set `O` of a finite-dimensional
space `E`, `U ⊆ ℂ` open, and `u_ν` `C¹` maps that are `J_ν`-holomorphic on `U`. If `u_ν → v` locally
uniformly on `U`, where `v` is continuous with values in `O`, then on every compact `K ⊆ U` the
derivatives `Du_ν` are bounded uniformly for all large `ν`. -/
theorem exists_bound_fderiv_of_tendstoLocallyUniformlyOn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O : Set E) (hJ : IsAlmostComplexOn J O) (hJν : ∀ ν, IsAlmostComplexOn (Jν ν) O)
    (hconv : TendstoCInftyLocOn Jν J O) (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) U) (hhol : ∀ ν, IsJHolomorphicOn (Jν ν) U (u ν))
    (v : ℂ → E) (hv : ContinuousOn v U) (hvO : MapsTo v U O)
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ K, ‖fderiv ℝ (u ν) z‖ ≤ M := by
  first
  | exact _root_.solution J Jν O hJ hJν hconv U hU u hu hhol v hv hvO hlim
  | (apply _root_.solution <;> assumption)

end JHolomorphic
