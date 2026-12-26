import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.Thm_FiniteEnergyPlane_exists_injOn_of_norm_fderivWithin_sub_le
import Theorems.Thm_FlowCalculus_fderiv_comp_time_space_apply

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem nsc_liouville_add_smul {n : ℕ} (x u v : V n) (a : ℝ) :
    liouville x (a • u + v) = a * liouville x u + liouville x v := by
  unfold liouville omega0 dot
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_div, mul_div_assoc, mul_left_comm]
  rw [← Finset.mul_sum]; ring

/-- A smooth family of functions vanishing at the parameter `0` and off a compact set is `C^k`-small. -/
private theorem nsc_small {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : P × ℂ → E) (hD : ContDiff ℝ ∞ D) (h0 : ∀ z, D (0, z) = 0) (K : Set ℂ)
    (hK : IsCompact K) (hoff : ∀ p, ∀ z ∉ K, (fun w => D (p, w)) =ᶠ[𝓝 z] fun _ => 0) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => D (p, w)) z‖ ≤ ε := by
  have hform : ∀ (m : ℕ) (p : P) (z : ℂ), iteratedFDeriv ℝ m (fun w => D (p, w)) z =
      (iteratedFDeriv ℝ m D (p, z)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P ℂ := by
    intro m p z
    have h1 : (fun w => D (p, w)) = (fun q => D ((p, 0) + q)) ∘ ContinuousLinearMap.inr ℝ P ℂ := by
      funext w; simp
    have h2 : ContDiff ℝ ∞ fun q : P × ℂ => D ((p, 0) + q) :=
      hD.comp (contDiff_const.add contDiff_id)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 z (i := m) (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp
  have hm : ∀ m : ℕ, ∀ᶠ p in 𝓝 (0 : P), ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => D (p, w)) z‖ < ε := by
    intro m
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : Continuous (iteratedFDeriv ℝ m D) :=
      hD.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have hc2 : Continuous fun q : P × ℂ => ‖iteratedFDeriv ℝ m D q - iteratedFDeriv ℝ m D (0, q.2)‖ :=
      (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
    have hev := (hc2.tendsto ((0 : P), z)).eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [hev] with q hq
    refine lt_of_le_of_lt ?_ hq
    have hz : iteratedFDeriv ℝ m (fun w => D ((0 : P), w)) q.2 = 0 := by
      have : (fun w => D ((0 : P), w)) = fun _ => 0 := funext h0
      rw [this]
      exact congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (n := m)) q.2
    have h3 : iteratedFDeriv ℝ m (fun w => D (q.1, w)) q.2 =
        (iteratedFDeriv ℝ m D q - iteratedFDeriv ℝ m D (0, q.2)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inr ℝ P ℂ := by
      rw [← sub_zero (iteratedFDeriv ℝ m (fun w => D (q.1, w)) q.2), ← hz, hform, hform]
      rfl
    rw [h3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ P ℂ
  have hall : ∀ᶠ p in 𝓝 (0 : P), ∀ m ∈ Finset.range (k + 1), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (fun w => D (p, w)) z‖ < ε :=
    (Finset.eventually_all _).2 fun m _ => hm m
  filter_upwards [hall] with p hp m hmk z
  by_cases hz : z ∈ K
  · exact (hp m (Finset.mem_range.2 (by omega)) z hz).le
  · rw [((hoff p z hz).iteratedFDeriv ℝ m).eq_of_nhds]
    have := congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℂ) (F := E) (n := m)) z
    rw [show iteratedFDeriv ℝ m (fun _ : ℂ => (0 : E)) z = 0 from this, norm_zero]
    exact hε.le

private theorem eventually_exists_embeddedDisk_charField_add_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : P → ℂ → ℝ)
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) (hh0 : ∀ z, h 0 z = 0) (K : Set ℂ)
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ p, tsupport (h p) ⊆ K) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      ∀ z, charField e' z = charField e z + (⟨dt (h p) z, -ds (h p) z⟩ : ℂ) := by
  obtain ⟨hecd, -, heS, heinj, heD⟩ := he
  obtain ⟨Φ, hΦ, hΦ0, -, -, hΦH, hΦS⟩ := exists_reebFlow H hH
  have hr0 : 0 < r := by linarith
  have hed : Differentiable ℝ e := hecd.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hKρ : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) r) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ hr0.ne']; exact nonempty_ball.2 hr0)
  have hdH : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using heS hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  obtain ⟨δ, hδ, hstab⟩ := exists_injOn_of_norm_fderivWithin_sub_le (closedBall (0 : ℂ) r)
    (isCompact_closedBall 0 r) (convex_closedBall _ _) hu e (hecd.of_le (by simp)).contDiffOn
    (heinj.mono hKρ) (fun z hz => by
      rw [(hed z).fderivWithin (hu z hz)]; exact heD z (hKρ hz))
  set D : P × ℂ → V 1 := fun q => Φ (h q.1 q.2) (e q.2) - e q.2 with hDd
  have hDc : ContDiff ℝ ∞ D := by
    have h1 : ContDiff ℝ ∞ fun q : P × ℂ => e q.2 := hecd.comp contDiff_snd
    exact (hΦ.comp (hh.prodMk h1)).sub h1
  have hpc : ∀ p, ContDiff ℝ ∞ (h p) := fun p => hh.comp (contDiff_const.prodMk contDiff_id)
  have hoff0 : ∀ p, ∀ z ∉ K, h p =ᶠ[𝓝 z] fun _ => 0 := fun p z hz => by
    filter_upwards [(isClosed_tsupport (h p)).isOpen_compl.mem_nhds fun h' => hz (hsupp p h')] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hoff : ∀ p, ∀ z ∉ K, (fun w => D (p, w)) =ᶠ[𝓝 z] fun _ => 0 := fun p z hz => by
    filter_upwards [hoff0 p z hz] with y hy
    simp only [hDd, hy, hΦ0, sub_self]
  have hD0 : ∀ z, D (0, z) = 0 := fun z => by simp only [hDd, hh0, hΦ0, sub_self]
  filter_upwards [nsc_small D hDc hD0 K hK hoff k ε hε, nsc_small D hDc hD0 K hK hoff 1 δ hδ] with p hp1 hp2
  set e' : ℂ → V 1 := fun z => Φ (h p z) (e z) with he'
  have he'cd : ContDiff ℝ ∞ e' := hΦ.comp ((hpc p).prodMk hecd)
  have he'd : Differentiable ℝ e' := he'cd.differentiable (by simp)
  have hdiff : (fun w => D (p, w)) = fun w => e' w - e w := rfl
  obtain ⟨hinj, himm⟩ := hstab e' he'd.differentiableOn fun z hz => by
    have h0 := hp2 0 (by norm_num) z
    have h1 := hp2 1 le_rfl z
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one, hdiff, fderiv_fun_sub (he'd z) (hed z)] at h1
    rw [(he'd z).fderivWithin (hu z hz), (hed z).fderivWithin (hu z hz)]
    exact ⟨h0, h1⟩
  have hee : ∀ z ∉ K, e' =ᶠ[𝓝 z] e := fun z hz => by
    filter_upwards [hoff0 p z hz] with y hy
    simp only [he', hy, hΦ0]
  refine ⟨e', ⟨he'cd, hr, fun z hz => ?_, hinj.mono ball_subset_closedBall, fun z hz => ?_⟩, hee,
    hp1, fun z => ?_⟩
  · show H (Φ (h p z) (e z)) = 1
    rw [hΦH]; exact heS (hKρ (ball_subset_closedBall hz))
  · have hz' := ball_subset_closedBall hz
    have := himm z hz'
    rwa [(he'd z).fderivWithin (hu z hz')] at this
  by_cases hzK : z ∈ K
  · have hform : ∀ w, liouville (e' z) (fderiv ℝ e' z w) =
        liouville (e z) (fderiv ℝ e z w) + fderiv ℝ (h p) z w := by
      intro w
      have hzρ := hKρ (ball_subset_closedBall (hKr hzK))
      have hxS := heS hzρ
      obtain ⟨hd1, hd2, hd3⟩ := hΦS (h p z) (e z) hxS
      have hR1 : liouville (e' z) (reeb H (e' z)) = 1 :=
        (reeb_spec H hH _ (by show H (Φ _ _) = 1; rw [hΦH]; exact hxS)).2.1
      have hform := FlowCalculus.fderiv_comp_time_space_apply Φ (h p) e z
        (hΦ.differentiable (by simp) _) ((hpc p).differentiable (by simp) z) (hed z) w
      rw [hd1.deriv, ← hd2, ← map_smul, ← map_add] at hform
      rw [show fderiv ℝ e' z w = _ from hform, map_add, map_smul, hd2, nsc_liouville_add_smul,
        hd3 _ (hdH z hzρ w)]
      rw [show Φ (h p z) (e z) = e' z from rfl, hR1, mul_one, add_comm]
    apply Complex.ext
    · simp only [charField, dt, Complex.add_re, hform]
    · simp only [charField, ds, Complex.add_im, hform]; ring
  · have h1 := (hee z hzK).fderiv_eq (𝕜 := ℝ)
    have h2 := (hoff0 p z hzK).fderiv_eq (𝕜 := ℝ)
    have h3 := (hee z hzK).eq_of_nhds
    apply Complex.ext <;> simp [charField, dt, ds, h1, h2, h3]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : P → ℂ → ℝ)
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) (hh0 : ∀ z, h 0 z = 0) (K : Set ℂ)
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ p, tsupport (h p) ⊆ K) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      ∀ z, charField e' z = charField e z + (⟨dt (h p) z, -ds (h p) z⟩ : ℂ) :=
  eventually_exists_embeddedDisk_charField_add_aux H hH e ρ he r hr hrρ h hh hh0 K hK hKr hsupp k ε hε

end

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Exact changes of the characteristic field with `C^k` control. Let `e` embed the disk of radius `ρ` into `S`, let `1 < r < ρ`, and let
`h p`, `p ∈ P`, be a smooth family of functions on `ℂ` with `h 0 = 0`, all supported in one compact subset `K` of the open disk of radius `r`.
For every `k` and `ε > 0` and all `p` close to `0` there is a disk `e'`, embedded on the disk of radius `r` and equal to `e` near every point
off `K`, such that all derivatives of `e' - e` of order at most `k` are bounded by `ε` and the characteristic field of `e'` is
`charField e + (∂ₜ(h p), -∂ₛ(h p))`. -/
theorem eventually_exists_embeddedDisk_charField_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : P → ℂ → ℝ)
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) (hh0 : ∀ z, h 0 z = 0) (K : Set ℂ)
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ p, tsupport (h p) ⊆ K) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      ∀ z, charField e' z = charField e z + (⟨dt (h p) z, -ds (h p) z⟩ : ℂ) := by
  first
  | exact _root_.solution H hH e ρ he r hr hrρ h hh hh0 K hK hKr hsupp k ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
