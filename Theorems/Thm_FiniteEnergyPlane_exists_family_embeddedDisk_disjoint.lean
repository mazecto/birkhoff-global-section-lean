import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_fderiv_proj_eq_zero_iff

section




namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff

private theorem npo_ne_zero (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) :
    x ≠ 0 := by
  rintro rfl
  have := hH.2.2 _ hx
  rw [map_zero] at this
  exact lt_irrefl _ this

private theorem npo_proj_self (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) :
    proj H x = x := by
  simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos

/-- The radial projection has derivative the identity on `T_x S`. -/
private theorem npo_proj_fderiv (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1)
    {v : V 1} (hv : fderiv ℝ H x v = 0) : fderiv ℝ (proj H) x v = v := by
  have hne := npo_ne_zero H hH hx
  have hself := npo_proj_self H hH hx
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) x :=
    ((contDiffAt_aCoord_proj H hH x hne).2.differentiableAt (by simp)).hasFDerivAt
  have hp' : HasFDerivAt (proj H) (fderiv ℝ (proj H) x) (proj H x) := by rw [hself]; exact hp
  have hH' : HasFDerivAt H (fderiv ℝ H x) (proj H x) := by
    rw [hself]; exact (hH.1.differentiable (by simp) x).hasFDerivAt
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hne
  have h1 : (fderiv ℝ (proj H) x).comp (fderiv ℝ (proj H) x) = fderiv ℝ (proj H) x := by
    refine HasFDerivAt.unique ((hp'.comp x hp).congr_of_eventuallyEq ?_) hp
    filter_upwards [hnear] with y hy
    exact (npo_proj_self H hH (proj_mem_energySurface H hH y hy)).symm
  have h2 : (fderiv ℝ H x).comp (fderiv ℝ (proj H) x) = 0 := by
    refine HasFDerivAt.unique ((hH'.comp x hp).congr_of_eventuallyEq
      (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
    filter_upwards [hnear] with y hy
    exact (proj_mem_energySurface H hH y hy).symm
  have h3 : fderiv ℝ (proj H) x (fderiv ℝ (proj H) x v - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun L => L v) h1
  obtain ⟨c, hc⟩ := (fderiv_proj_eq_zero_iff H hH x hne _).1 h3
  have h4 : fderiv ℝ H x (fderiv ℝ (proj H) x v - v) = 0 := by
    rw [map_sub, hv, sub_zero]
    exact congrArg (fun L => L v) h2
  rw [hc, map_smul, smul_eq_mul] at h4
  have h5 : c = 0 := (mul_eq_zero.1 h4).resolve_right (hH.2.2 x hx).ne'
  rw [h5, zero_smul] at hc
  exact sub_eq_zero.1 hc

/-- A disk thickened in the direction `N`, inside `S`. -/
private noncomputable def npoT (H : V 1 → ℝ) (e N : ℂ → V 1) (p : ℂ × ℝ) : V 1 :=
  proj H (e p.1 + p.2 • N p.1)

section
variable (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e N : ℂ → V 1) (ρ : ℝ)
  (he : IsEmbeddedDisk H e ρ) (hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ N ζ)
  (hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (N ζ) = 0)
include hH he hN

private theorem npoT_zero {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) : npoT H e N (ζ, 0) = e ζ := by
  simp only [npoT, zero_smul, add_zero]
  exact npo_proj_self H hH (he.2.2.1 hζ)

private theorem npoT_nice {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) :
    ∀ᶠ p in 𝓝 ((ζ, 0) : ℂ × ℝ), ContDiffAt ℝ ∞ (npoT H e N) p ∧ H (npoT H e N p) = 1 := by
  have hin : ∀ p : ℂ × ℝ, p.1 ∈ ball (0 : ℂ) ρ →
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => e p.1 + p.2 • N p.1) p := fun p hp =>
    (he.1.contDiffAt.comp p contDiffAt_fst).add
      (contDiffAt_snd.smul ((hN p.1 hp).comp p contDiffAt_fst))
  have h1 : ∀ᶠ p in 𝓝 ((ζ, 0) : ℂ × ℝ), p.1 ∈ ball (0 : ℂ) ρ :=
    continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds hζ)
  have h2 : ∀ᶠ p in 𝓝 ((ζ, 0) : ℂ × ℝ), e p.1 + p.2 • N p.1 ≠ 0 :=
    (hin (ζ, 0) hζ).continuousAt.eventually_ne (by
      simpa using npo_ne_zero H hH (he.2.2.1 hζ))
  filter_upwards [h1, h2] with p hp1 hp2
  exact ⟨(contDiffAt_aCoord_proj H hH _ hp2).2.comp p (hin p hp1),
    proj_mem_energySurface H hH _ hp2⟩

include hNT in
private theorem npoT_fderiv {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) ρ) (v : ℂ) (s : ℝ) :
    fderiv ℝ (npoT H e N) (ζ, 0) (v, s) = fderiv ℝ e ζ v + s • N ζ := by
  have hx : H (e ζ) = 1 := he.2.2.1 hζ
  have hed : HasFDerivAt e (fderiv ℝ e ζ) ζ := (he.1.differentiable (by simp) ζ).hasFDerivAt
  have hNd : HasFDerivAt N (fderiv ℝ N ζ) ζ := ((hN ζ hζ).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (Prod.fst : ℂ × ℝ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) (ζ, 0) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℂ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) (ζ, 0) :=
    hasFDerivAt_snd
  have h1 := (hed.comp (ζ, (0 : ℝ)) hf).add (hs.smul (hNd.comp (ζ, (0 : ℝ)) hf))
  have hp : HasFDerivAt (proj H) (fderiv ℝ (proj H) (e ζ))
      ((fun p : ℂ × ℝ => e p.1 + p.2 • N p.1) (ζ, 0)) := by
    simp only [zero_smul, add_zero]
    exact ((contDiffAt_aCoord_proj H hH _ (npo_ne_zero H hH hx)).2.differentiableAt
      (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (npoT H e N) _ (ζ, (0 : ℝ)) := hp.comp (ζ, (0 : ℝ)) h1
  rw [h2.fderiv]
  have hT : fderiv ℝ H (e ζ) (fderiv ℝ e ζ v) = 0 := by
    have hHd : HasFDerivAt H (fderiv ℝ H (e ζ)) (e ζ) := (hH.1.differentiable (by simp) _).hasFDerivAt
    have h3 : (fderiv ℝ H (e ζ)).comp (fderiv ℝ e ζ) = 0 := by
      refine HasFDerivAt.unique ((hHd.comp ζ hed).congr_of_eventuallyEq
        (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
      exact (he.2.2.1 hw).symm
    exact congrArg (fun L => L v) h3
  have h4 := npo_proj_fderiv H hH hx (v := fderiv ℝ e ζ v + s • N ζ)
    (by rw [map_add, map_smul, hT, hNT ζ hζ]; simp)
  simpa using h4

end

private theorem npo_injOn_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private theorem npo_inj_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {x : E} (hf : HasStrictFDerivAt f f' x) (hinj : Function.Injective f') :
    ∃ u ∈ 𝓝 x, InjOn f u := by
  obtain ⟨δ, hδ, h⟩ := npo_injOn_ball hf hinj
  exact ⟨_, ball_mem_nhds x hδ, h⟩

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff

/-! ### A normal field -/

/-- The triple product in `ℝ⁴`. -/
private def npoX (a b c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a 1 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 1 * c 3 - b 3 * c 1) + a 3 * (b 1 * c 2 - b 2 * c 1),
    -(a 0 * (b 2 * c 3 - b 3 * c 2) - a 2 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 2 - b 2 * c 0)),
    a 0 * (b 1 * c 3 - b 3 * c 1) - a 1 * (b 0 * c 3 - b 3 * c 0) + a 3 * (b 0 * c 1 - b 1 * c 0),
    -(a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0))]

/-- The Euclidean product on `ℝ⁴`. -/
private def npoD (u v : Fin 4 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

private theorem npoD_pos {u : Fin 4 → ℝ} (h : u ≠ 0) : 0 < npoD u u := by
  have h0 : 0 ≤ npoD u u := by
    unfold npoD; nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2),
      mul_self_nonneg (u 3)]
  refine lt_of_le_of_ne h0 fun h1 => h ?_
  unfold npoD at h1
  have a0 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  have a1 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  have a2 : u 2 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  have a3 : u 3 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
  funext i; fin_cases i <;> assumption

private theorem npoX_orth (a b c : Fin 4 → ℝ) :
    npoD (npoX a b c) a = 0 ∧ npoD (npoX a b c) b = 0 ∧ npoD (npoX a b c) c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [npoD, npoX] <;> ring

private theorem npoX_sq (a b c : Fin 4 → ℝ) (h1 : npoD a c = 0) (h2 : npoD b c = 0) :
    npoD (npoX a b c) (npoX a b c) =
      npoD c c * (npoD a a * npoD b b - npoD a b * npoD a b) := by
  have : npoD (npoX a b c) (npoX a b c) =
      npoD c c * (npoD a a * npoD b b - npoD a b * npoD a b)
        + npoD a c * (2 * npoD a b * npoD b c - npoD b b * npoD a c)
        - npoD a a * npoD b c * npoD b c := by
    simp [npoD, npoX]; ring
  rw [this, h1, h2]; ring

private theorem npo_fderiv_grad (H : V 1 → ℝ) (y v : V 1) : fderiv ℝ H y v = npoD (grad H y) v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  change ∑ k : Fin 4, fderiv ℝ H y (Pi.single k ((v : Fin 4 → ℝ) k)) = _
  have h : ∀ k : Fin 4, fderiv ℝ H y (Pi.single k ((v : Fin 4 → ℝ) k)) =
      (v : Fin 4 → ℝ) k * (grad H y : Fin 4 → ℝ) k := fun k => by
    rw [show (Pi.single k ((v : Fin 4 → ℝ) k) : V 1) =
      ((v : Fin 4 → ℝ) k) • (Pi.single k 1 : V 1) by rw [← Pi.single_smul]; simp]
    rw [map_smul, smul_eq_mul]; rfl
  simp only [h]
  rw [Fin.sum_univ_four]
  unfold npoD; ring

/-- A normal field of a disk in `S`. -/
private noncomputable def npoN (H : V 1 → ℝ) (e : ℂ → V 1) (z : ℂ) : V 1 :=
  npoX (ds e z) (dt e z) (grad H (e z))

private theorem npoN_contDiff (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (npoN H e) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ e) := he.fderiv_right (by simp)
  have h1 : ∀ k : Fin 4, ContDiff ℝ ∞ fun z => (ds e z : Fin 4 → ℝ) k := fun k =>
    contDiff_pi.1 (hd.clm_apply contDiff_const) k
  have h2 : ∀ k : Fin 4, ContDiff ℝ ∞ fun z => (dt e z : Fin 4 → ℝ) k := fun k =>
    contDiff_pi.1 (hd.clm_apply contDiff_const) k
  have h3 : ∀ k : Fin 4, ContDiff ℝ ∞ fun z => (grad H (e z) : Fin 4 → ℝ) k := fun k =>
    ((hH.fderiv_right (m := ∞) (by simp)).comp he).clm_apply contDiff_const
  refine contDiff_pi.2 fun k => ?_
  change Fin 4 at k
  fin_cases k <;> simp only [npoN, npoX] <;> simp <;> fun_prop

private theorem npoN_spec (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
    fderiv ℝ H (e z) (npoN H e z) = 0 ∧
      ∀ (v : ℂ) (s : ℝ), fderiv ℝ e z v + s • npoN H e z = 0 → v = 0 ∧ s = 0 := by
  have hx : H (e z) = 1 := he.2.2.1 hz
  have hi := he.2.2.2.2 z hz
  have hcomm : ∀ u v, npoD u v = npoD v u := fun u v => by unfold npoD; ring
  have hT : ∀ v, npoD (fderiv ℝ e z v) (grad H (e z)) = 0 := by
    intro v
    rw [hcomm, ← npo_fderiv_grad]
    have hHd : HasFDerivAt H (fderiv ℝ H (e z)) (e z) := (hH.1.differentiable (by simp) _).hasFDerivAt
    have h3 : (fderiv ℝ H (e z)).comp (fderiv ℝ e z) = 0 := by
      refine HasFDerivAt.unique ((hHd.comp z (he.1.differentiable (by simp) z).hasFDerivAt
        ).congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ)) ?_) (hasFDerivAt_const _ _)
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (he.2.2.1 hw).symm
    exact congrArg (fun L => L v) h3
  obtain ⟨o1, o2, o3⟩ := npoX_orth (ds e z) (dt e z) (grad H (e z))
  have hg : (grad H (e z) : Fin 4 → ℝ) ≠ 0 := by
    intro h0
    have := hH.2.2 _ hx
    rw [npo_fderiv_grad, h0] at this
    simp [npoD] at this
  have hne : ∀ v : ℂ, v ≠ 0 → fderiv ℝ e z v ≠ 0 := fun v hv h => hv (hi (by rw [h, map_zero]))
  have haa : 0 < npoD (ds e z) (ds e z) := npoD_pos (hne 1 one_ne_zero)
  have hN : 0 < npoD (npoN H e z) (npoN H e z) := by
    refine lt_of_lt_of_eq ?_ (npoX_sq (ds e z) (dt e z) (grad H (e z)) (hT _) (hT _)).symm
    refine mul_pos (npoD_pos hg) ?_
    have hw : fderiv ℝ e z (npoD (ds e z) (ds e z) • Complex.I - npoD (ds e z) (dt e z) • 1) ≠ 0 := by
      refine hne _ fun h => ?_
      have := congrArg Complex.im h
      simp at this
      exact haa.ne' this
    have h1 := npoD_pos hw
    have h2 : fderiv ℝ e z (npoD (ds e z) (ds e z) • Complex.I - npoD (ds e z) (dt e z) • 1) =
        npoD (ds e z) (ds e z) • dt e z - npoD (ds e z) (dt e z) • ds e z := by
      rw [map_sub, map_smul, map_smul]; rfl
    rw [h2] at h1
    generalize (ds e z : V 1) = a at *
    generalize (dt e z : V 1) = b at *
    have h3 : npoD (npoD a a • b - npoD a b • a) (npoD a a • b - npoD a b • a) =
        npoD a a * (npoD a a * npoD b b - npoD a b * npoD a b) := by
      have hc : ∀ k : Fin 4, (npoD a a • b - npoD a b • a : V 1) k =
        npoD a a * (b : Fin 4 → ℝ) k - npoD a b * (a : Fin 4 → ℝ) k := fun k => rfl
      generalize hA : npoD a a = A at *
      generalize hB : npoD a b = B at *
      unfold npoD
      rw [hc 0, hc 1, hc 2, hc 3]
      unfold npoD at hA hB
      linear_combination (B ^ 2) * hA - (2 * A * B) * hB
    rw [h3] at h1
    exact (mul_pos_iff_of_pos_left haa).1 h1
  refine ⟨by rw [npo_fderiv_grad, hcomm]; exact o3, fun v s h => ?_⟩
  have hdec : fderiv ℝ e z v = v.re • ds e z + v.im • dt e z := by
    unfold ds dt
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hs : s = 0 := by
    have h1 : npoD (npoN H e z) (fderiv ℝ e z v + s • npoN H e z) =
        v.re * npoD (npoN H e z) (ds e z) + v.im * npoD (npoN H e z) (dt e z) +
          s * npoD (npoN H e z) (npoN H e z) := by
      rw [hdec]
      have hc : ∀ k : Fin 4, (v.re • ds e z + v.im • dt e z + s • npoN H e z : V 1) k =
        v.re * (ds e z : Fin 4 → ℝ) k + v.im * (dt e z : Fin 4 → ℝ) k +
          s * (npoN H e z : Fin 4 → ℝ) k := fun k => rfl
      conv_lhs => unfold npoD
      rw [hc 0, hc 1, hc 2, hc 3]
      unfold npoD; ring
    rw [h] at h1
    have h0 : npoD (npoN H e z) (0 : V 1) = 0 := by
      have hc : ∀ k : Fin 4, (0 : V 1) k = 0 := fun k => rfl
      unfold npoD; rw [hc 0, hc 1, hc 2, hc 3]; ring
    rw [h0] at h1
    have o1' : npoD (npoN H e z) (ds e z) = 0 := o1
    have o2' : npoD (npoN H e z) (dt e z) = 0 := o2
    rw [o1', o2'] at h1
    have : s * npoD (npoN H e z) (npoN H e z) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hN.ne'
  refine ⟨?_, hs⟩
  rw [hs, zero_smul, add_zero] at h
  by_contra hv
  exact hne v hv h

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff

/-- The thickened disk is injective and immersive near a compact disk. -/
private theorem npo_thick (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hrρ : r < ρ) :
    ∃ η > 0, (∀ z ∈ closedBall (0 : ℂ) r, ∀ s : ℝ, |s| < η →
        ContDiffAt ℝ ∞ (npoT H e (npoN H e)) (z, s) ∧ H (npoT H e (npoN H e) (z, s)) = 1 ∧
          Function.Injective (fderiv ℝ (npoT H e (npoN H e)) (z, s))) ∧
      ∀ z ∈ closedBall (0 : ℂ) r, ∀ s : ℝ, |s| < η → ∀ w ∈ closedBall (0 : ℂ) r, ∀ s' : ℝ,
        |s'| < η → npoT H e (npoN H e) (z, s) = npoT H e (npoN H e) (w, s') → z = w ∧ s = s' := by
  set F := npoT H e (npoN H e) with hF
  have hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ (npoN H e) ζ := fun ζ _ =>
    (npoN_contDiff H hH.1 e he.1).contDiffAt
  have hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (npoN H e ζ) = 0 := fun ζ hζ =>
    (npoN_spec H hH e ρ he hζ).1
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hinc : Continuous fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ) := by fun_prop
  let S : Set (ℂ × ℝ) := (fun ζ : ℂ => ((ζ, 0) : ℂ × ℝ)) '' closedBall 0 r
  have hS : IsCompact S := (isCompact_closedBall _ _).image hinc
  have hnice := fun ζ (hζ : ζ ∈ closedBall (0 : ℂ) r) =>
    npoT_nice H hH e (npoN H e) ρ he hN (hsub hζ)
  have himm : ∀ ζ ∈ closedBall (0 : ℂ) r, Function.Injective (fderiv ℝ F (ζ, 0)) := by
    intro ζ hζ
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, s⟩ h
    rw [npoT_fderiv H hH e (npoN H e) ρ he hN hNT (hsub hζ)] at h
    obtain ⟨h1, h2⟩ := (npoN_spec H hH e ρ he (hsub hζ)).2 v s h
    rw [h1, h2]; rfl
  have hSn : ∀ ζ ∈ closedBall (0 : ℂ) r, ContDiffAt ℝ ∞ F (ζ, 0) := fun ζ hζ =>
    (hnice ζ hζ).self_of_nhds.1
  have hSinj : InjOn F S := by
    rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩ h
    have h1 := npoT_zero H hH e (npoN H e) ρ he hN (hsub hζ)
    have h2 := npoT_zero H hH e (npoN H e) ρ he hN (hsub hζ')
    have h3 : e ζ = e ζ' := by rw [← h1, ← h2]; exact h
    rw [he.2.2.2.1 (hsub hζ) (hsub hζ') h3]
  obtain ⟨t, ht, htinj⟩ := hSinj.exists_mem_nhdsSet hS
    (by rintro _ ⟨ζ, hζ, rfl⟩; exact (hSn ζ hζ).continuousAt)
    (by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact npo_inj_near ((hSn ζ hζ).hasStrictFDerivAt (by simp)) (himm ζ hζ))
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) r, (z, s) ∈ t ∧
      ContDiffAt ℝ ∞ F (z, s) ∧ H (F (z, s)) = 1 ∧ Function.Injective (fderiv ℝ F (z, s)) := by
    refine (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually fun z hz => ?_
    have hsw : Tendsto (fun q : ℝ × ℂ => ((q.2, q.1) : ℂ × ℝ)) (𝓝 (0, z)) (𝓝 (z, 0)) :=
      (continuous_snd.prodMk continuous_fst).tendsto (0, z)
    have h1 : ∀ᶠ p in 𝓝 ((z, 0) : ℂ × ℝ), p ∈ t := mem_nhdsSet_iff_forall.1 ht _ ⟨z, hz, rfl⟩
    have h2 : ∀ᶠ p in 𝓝 ((z, 0) : ℂ × ℝ), Function.Injective (fderiv ℝ F p) :=
      ((hSn z hz).fderiv_right (m := 0) (by simp)).continuousAt.preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds (himm z hz))
    filter_upwards [hsw.eventually h1, hsw.eventually (hnice z hz), hsw.eventually h2]
      with q q1 q2 q3 using ⟨q1, q2.1, q2.2, q3⟩
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hb : ∀ s : ℝ, |s| < η → s ∈ ball (0 : ℝ) η := fun s hs => by simpa using hs
  refine ⟨η, hη, fun z hz s hs => (hηb s (hb s hs) z hz).2, fun z hz s hs w hw s' hs' h => ?_⟩
  have := htinj (hηb s (hb s hs) z hz).1 (hηb s' (hb s' hs') w hw).1 h
  exact Prod.ext_iff.1 this

private theorem npo_push (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ) (h : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ ball 0 r) :
    ∃ E : ℝ → ℂ → V 1, E 0 = e ∧ (∀ t z, h z = 0 → E t z = e z) ∧
      (∀ t z, h z = 0 → fderiv ℝ h z = 0 → fderiv ℝ (E t) z = fderiv ℝ e z) ∧
      (∀ z, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => E p.1 p.2) (0, z)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsEmbeddedDisk H (E t) r) ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        E p.1 z = E p.2 w → z = w ∧ (h z = 0 ∨ p.1 = p.2) := by
  classical
  obtain ⟨η, hη, hF1, hF2⟩ := npo_thick H hH e ρ he r hrρ
  have hN : ∀ ζ ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ ∞ (npoN H e) ζ := fun ζ _ =>
    (npoN_contDiff H hH.1 e he.1).contDiffAt
  have hNT : ∀ ζ ∈ ball (0 : ℂ) ρ, fderiv ℝ H (e ζ) (npoN H e ζ) = 0 := fun ζ hζ =>
    (npoN_spec H hH e ρ he hζ).1
  have hsub : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  have hF0 := fun ζ (hζ : ζ ∈ ball (0 : ℂ) r) =>
    npoT_zero H hH e (npoN H e) ρ he hN (hsub hζ)
  have hFd := fun ζ (hζ : ζ ∈ ball (0 : ℂ) r) =>
    npoT_fderiv H hH e (npoN H e) ρ he hN hNT (hsub hζ)
  set F := npoT H e (npoN H e) with hF
  let E : ℝ → ℂ → V 1 := fun t z => if z ∈ ball (0 : ℂ) r then F (z, t * h z) else e z
  have hEin : ∀ t, ∀ z ∈ ball (0 : ℂ) r, E t z = F (z, t * h z) := fun t z hz => if_pos hz
  have hE0 : ∀ t z, h z = 0 → E t z = e z := by
    intro t z hz
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · rw [hEin t z hzr, hz, mul_zero]; exact hF0 z hzr
    · exact if_neg hzr
  have hout : ∀ z ∉ ball (0 : ℂ) r, ∀ᶠ w in 𝓝 z, h w = 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h1 => hz (hsupp h1)
  have hEn : ∀ t, ∀ z ∈ ball (0 : ℂ) r, E t =ᶠ[𝓝 z] fun w => F (w, t * h w) := fun t z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hEin t w hw
  have hEo : ∀ t, ∀ z ∉ ball (0 : ℂ) r, E t =ᶠ[𝓝 z] e := fun t z hz => by
    filter_upwards [hout z hz] with w hw using hE0 t w hw
  -- `h` is bounded
  have hcomp : HasCompactSupport h :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_tsupport h)
      (hsupp.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hh.continuous.bounded_above_of_compact_support hcomp
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, |t * h z| < η := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * (|M| + 1) < η := by
      have : Tendsto (fun t : ℝ => |t| * (|M| + 1)) (𝓝 0) (𝓝 (|0| * (|M| + 1))) :=
        (continuous_abs.mul continuous_const).tendsto 0
      rw [abs_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds hη)
    filter_upwards [h1] with t ht z
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)) ht
    have := hM z
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  have hκ : ∀ t z, HasFDerivAt (fun w : ℂ => ((w, t * h w) : ℂ × ℝ))
      ((ContinuousLinearMap.id ℝ ℂ).prod (t • fderiv ℝ h z)) z := fun t z =>
    (hasFDerivAt_id z).prodMk ((hh.differentiable (by simp) z).hasFDerivAt.const_mul t)
  refine ⟨E, ?_, hE0, ?_, ?_, ?_, ?_⟩
  · funext z
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · rw [hEin 0 z hzr, zero_mul]; exact hF0 z hzr
    · exact if_neg hzr
  · intro t z hz hdz
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · rw [(hEn t z hzr).fderiv_eq]
      have h1 : HasFDerivAt F (fderiv ℝ F (z, 0)) (z, t * h z) := by
        rw [hz, mul_zero]
        exact ((hF1 z (ball_subset_closedBall hzr) 0 (by simpa using hη)).1.differentiableAt
          (by simp)).hasFDerivAt
      have h2 := h1.comp z (hκ t z)
      have h3 : fderiv ℝ (fun w => F (w, t * h w)) z = _ := h2.fderiv
      rw [h3, hdz]
      ext1 v
      have h4 := hFd z hzr v 0
      rw [zero_smul, add_zero] at h4
      rw [← h4]
      simp
    · exact (hEo t z hzr).fderiv_eq
  · intro z
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · have h1 : ContDiffAt ℝ ∞ F (z, (0 : ℝ) * h z) := by
        rw [zero_mul]
        exact (hF1 z (ball_subset_closedBall hzr) 0 (by simpa using hη)).1
      have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ((p.2, p.1 * h p.2) : ℂ × ℝ)) (0, z) :=
        (contDiff_snd.prodMk (contDiff_fst.mul (hh.comp contDiff_snd))).contDiffAt
      refine (ContDiffAt.comp ((0 : ℝ), z) (g := F) h1 h2).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hzr)] with p hp
      exact hEin p.1 p.2 hp
    · refine (he.1.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hout z hzr)] with p hp
      exact hE0 p.1 p.2 hp
  · filter_upwards [hsmall] with t ht
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hr, ?_, ?_, ?_⟩
    · by_cases hzr : z ∈ ball (0 : ℂ) r
      · refine ContDiffAt.congr_of_eventuallyEq ?_ (hEn t z hzr)
        exact ContDiffAt.comp z (g := F) (hF1 z (ball_subset_closedBall hzr) _ (ht z)).1
          (contDiff_id.prodMk (contDiff_const.mul hh)).contDiffAt
      · exact he.1.contDiffAt.congr_of_eventuallyEq (hEo t z hzr)
    · intro z hz
      change H (E t z) = 1
      rw [hEin t z hz]
      exact (hF1 z (ball_subset_closedBall hz) _ (ht z)).2.1
    · intro z hz w hw hzw
      rw [hEin t z hz, hEin t w hw] at hzw
      exact (hF2 z (ball_subset_closedBall hz) _ (ht z) w (ball_subset_closedBall hw) _ (ht w)
        hzw).1
    · intro z hz
      obtain ⟨h1, -, h2⟩ := hF1 z (ball_subset_closedBall hz) _ (ht z)
      have h4 : HasFDerivAt F (fderiv ℝ F (z, t * h z)) (z, t * h z) :=
        (h1.differentiableAt (by simp)).hasFDerivAt
      have h5 := h4.comp z (hκ t z)
      have h3 : fderiv ℝ (fun w => F (w, t * h w)) z = _ := h5.fderiv
      rw [(hEn t z hz).fderiv_eq, h3]
      refine h2.comp fun a b hab => ?_
      exact (Prod.ext_iff.1 hab).1
  · have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ z, |p.1 * h z| < η :=
      (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually hsmall
    have h2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ z, |p.2 * h z| < η :=
      (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually hsmall
    filter_upwards [h1, h2] with p hp1 hp2 z hz w hw hzw
    rw [hEin _ z hz, hEin _ w hw] at hzw
    obtain ⟨h3, h4⟩ := hF2 z (ball_subset_closedBall hz) _ (hp1 z) w (ball_subset_closedBall hw) _
      (hp2 w) hzw
    subst h3
    refine ⟨rfl, ?_⟩
    rcases mul_eq_mul_right_iff.1 h4 with h5 | h5
    · exact Or.inr h5
    · exact Or.inl h5

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (h : ℂ → ℝ) (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ ball 0 r) :
    ∃ E : ℝ → ℂ → V 1, E 0 = e ∧ (∀ t z, h z = 0 → E t z = e z) ∧
      (∀ t z, h z = 0 → fderiv ℝ h z = 0 → fderiv ℝ (E t) z = fderiv ℝ e z) ∧
      (∀ z, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => E p.1 p.2) (0, z)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsEmbeddedDisk H (E t) r) ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        E p.1 z = E p.2 w → z = w ∧ (h z = 0 ∨ p.1 = p.2) :=
  npo_push H hH e ρ he r hr hrρ h hh hsupp

end

namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff

/-- Displacing a disk off itself inside `S`. Let `e` embed the disk of radius `ρ` into the strictly star-shaped level `S`, let
`1 < r < ρ`, and let `h` be a smooth function supported in the open disk of radius `r`. There is a family `E t`, `t ∈ ℝ`, of maps
`ℂ → V 1` with `E 0 = e`, jointly smooth near `t = 0`, such that `E t = e` where `h = 0`, with the same derivative where also
`dh = 0`; for `t` near `0`, `E t` embeds the disk of radius `r` into `S`; and for `s, t` near `0`, an equality `E s z = E t w` in
the disk of radius `r` holds only if `z = w` and either `h z = 0` or `s = t`. -/
theorem exists_family_embeddedDisk_disjoint (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (h : ℂ → ℝ) (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ ball 0 r) :
    ∃ E : ℝ → ℂ → V 1, E 0 = e ∧ (∀ t z, h z = 0 → E t z = e z) ∧
      (∀ t z, h z = 0 → fderiv ℝ h z = 0 → fderiv ℝ (E t) z = fderiv ℝ e z) ∧
      (∀ z, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => E p.1 p.2) (0, z)) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsEmbeddedDisk H (E t) r) ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
        E p.1 z = E p.2 w → z = w ∧ (h z = 0 ∨ p.1 = p.2) := by
  first
  | exact _root_.solution H hH e ρ he r hr hrρ h hh hsupp
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
