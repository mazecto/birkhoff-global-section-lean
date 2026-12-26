import Definitions.Def_FiniteEnergyPlane_Fredholm
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_StarShapedLevel_eventually_uniform_bounds
import Theorems.Thm_IteratedFDeriv_tendstoUniformlyOn_fderiv

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem ub_rep {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n) (hy : y ≠ 0) :
    H (proj H y) = 1 ∧ y = Real.exp (2 * aCoord H y) • proj H y := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  have h : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
    unfold scaleToS
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨h.2, ?_⟩
  unfold aCoord proj
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring, Real.exp_neg, Real.exp_log h.1, smul_smul,
    inv_mul_cancel₀ h.1.ne', one_smul]

private theorem ub_loc {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : ℕ → X → Y) (g : X → Y) (h : JHolomorphic.TendstoCInftyLocOn f g Set.univ) : TendstoLocallyUniformly f g atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have h0 := h K (Set.subset_univ _) hK 0
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε] with k hk x hx
  have := hk x hx
  rw [dist_eq_norm] at this ⊢
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at this
  exact this

private theorem exists_uniform_coordinate_bounds_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (A : ℝ) :
    ∃ K : Set (V n), IsCompact K ∧ K ⊆ {y | y ≠ 0} ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
      (∀ y : V n, y ≠ 0 → |aCoord (Hs k) y| ≤ A → y ∈ K) ∧
      ∀ (u : ℂ → V n) (z : ℂ), DifferentiableAt ℝ u z → u z ≠ 0 → |aCoord (Hs k) (u z)| ≤ A →
        ‖fderiv ℝ u z‖ ≤ M * gradNorm (Hs k) u z := by
  haveI : ProperSpace (V n) := FiniteDimensional.proper_real _
  have hfd : JHolomorphic.TendstoCInftyLocOn (fun k => fderiv ℝ (Hs k)) (fderiv ℝ H) Set.univ :=
    fun K hK hKc m => IteratedFDeriv.tendstoUniformlyOn_fderiv m (hconv K hK hKc (m + 1))
  obtain ⟨a, b, c₀, ha, hc₀, hab⟩ := StarShapedLevel.eventually_uniform_bounds (hH.1.of_le (by simp)) hH.2.1 hH.2.2
    (fun k => (hHs k).1.differentiable (by simp)) (fun k => (hHs k).2.1) (fun k => (hHs k).2.2) (ub_loc _ _ hconv)
    (ub_loc _ _ hfd)
  set P := max b 0 with hP
  have hP0 : 0 ≤ P := le_max_right _ _
  refine ⟨{y | Real.exp (-(2 * A)) * a ≤ ‖y‖ ∧ ‖y‖ ≤ Real.exp (2 * A) * P}, ?_, fun y hy => ?_,
    Real.exp (2 * A) * (2 * P + 1), by positivity, ?_⟩
  · refine (isCompact_closedBall (0 : V n) (Real.exp (2 * A) * P)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun y hy => ?_
    rw [mem_closedBall_zero_iff]; exact hy.2
  · exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hy.1)
  filter_upwards [hab] with k hk
  have hpb : ∀ y : V n, y ≠ 0 → a ≤ ‖proj (Hs k) y‖ ∧ ‖proj (Hs k) y‖ ≤ P := fun y hy => by
    have := hk _ (ub_rep _ (hHs k) y hy).1
    exact ⟨this.1, this.2.1.trans (le_max_left _ _)⟩
  constructor
  · intro y hy hya
    obtain ⟨h1, h2⟩ := hpb y hy
    have hn : ‖y‖ = Real.exp (2 * aCoord (Hs k) y) * ‖proj (Hs k) y‖ := by
      conv_lhs => rw [(ub_rep _ (hHs k) y hy).2]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    obtain ⟨h3, h4⟩ := abs_le.1 hya
    show _ ≤ ‖y‖ ∧ ‖y‖ ≤ _
    rw [hn]
    exact ⟨mul_le_mul (Real.exp_le_exp.2 (by linarith)) h1 ha.le (Real.exp_pos _).le,
      mul_le_mul (Real.exp_le_exp.2 (by linarith)) h2 (norm_nonneg _) (Real.exp_pos _).le⟩
  intro u z hu hne haA
  have hOo : IsOpen {y : V n | y ≠ 0} := isOpen_ne
  set α : ℂ → ℝ := fun w => aCoord (Hs k) (u w) with hα
  set p : ℂ → V n := fun w => proj (Hs k) (u w) with hp
  have hαd : HasFDerivAt α (fderiv ℝ α z) z :=
    (((contDiffAt_aCoord_proj _ (hHs k) _ hne).1.differentiableAt (by simp)).comp z hu).hasFDerivAt
  have hpd : HasFDerivAt p (fderiv ℝ p z) z :=
    (((contDiffAt_aCoord_proj _ (hHs k) _ hne).2.differentiableAt (by simp)).comp z hu).hasFDerivAt
  have hev : u =ᶠ[𝓝 z] fun w => Real.exp (2 * α w) • p w := by
    filter_upwards [hu.continuousAt.preimage_mem_nhds (hOo.mem_nhds hne)] with w hw
    exact (ub_rep _ (hHs k) _ hw).2
  have hD := ((hαd.const_mul 2).exp).smul hpd
  rw [(hD.congr_of_eventuallyEq hev).fderiv]
  set e := Real.exp (2 * α z) with he
  have he0 : 0 < e := Real.exp_pos _
  have heA : e ≤ Real.exp (2 * A) := Real.exp_le_exp.2 (by
    have := (abs_le.1 haA).2
    simp only [hα]
    linarith)
  have hpz : ‖p z‖ ≤ P := (hpb _ hne).2
  have hg : gradNorm (Hs k) u z = ‖fderiv ℝ α z‖ + ‖fderiv ℝ p z‖ := rfl
  rw [hg]
  have h1 : ‖e • fderiv ℝ p z‖ = e * ‖fderiv ℝ p z‖ := by
    rw [norm_smul, Real.norm_of_nonneg he0.le]
  have h2 : ‖(e • (2 : ℝ) • fderiv ℝ α z).smulRight (p z)‖ ≤ e * (2 * ‖fderiv ℝ α z‖) * P := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg he0.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hpz (by positivity)
  have hA0 := norm_nonneg (fderiv ℝ α z)
  have hp0 := norm_nonneg (fderiv ℝ p z)
  calc ‖e • fderiv ℝ p z + (e • (2 : ℝ) • fderiv ℝ α z).smulRight (p z)‖
      ≤ e * ‖fderiv ℝ p z‖ + e * (2 * ‖fderiv ℝ α z‖) * P := by
        rw [← h1]; exact (norm_add_le _ _).trans (add_le_add le_rfl h2)
    _ ≤ e * ((2 * P + 1) * (‖fderiv ℝ α z‖ + ‖fderiv ℝ p z‖)) := by
        nlinarith [mul_nonneg he0.le (mul_nonneg hP0 hp0), mul_nonneg he0.le hA0]
    _ ≤ Real.exp (2 * A) * ((2 * P + 1) * (‖fderiv ℝ α z‖ + ‖fderiv ℝ p z‖)) :=
        mul_le_mul_of_nonneg_right heA (by positivity)
    _ = _ := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (A : ℝ) :
    ∃ K : Set (V n), IsCompact K ∧ K ⊆ {y | y ≠ 0} ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
      (∀ y : V n, y ≠ 0 → |aCoord (Hs k) y| ≤ A → y ∈ K) ∧
      ∀ (u : ℂ → V n) (z : ℂ), DifferentiableAt ℝ u z → u z ≠ 0 → |aCoord (Hs k) (u z)| ≤ A →
        ‖fderiv ℝ u z‖ ≤ M * gradNorm (Hs k) u z :=
  exists_uniform_coordinate_bounds_of_level_tendsto_aux H hH Hs hHs hconv A

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Uniform bounds in the symplectizations of converging levels (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc`, with
strictly star-shaped levels. For every `A` there are a compact set `K` not containing `0` and `M` such that for large `k`, every
`y ≠ 0` with `|aCoord (Hs k) y| ≤ A` lies in `K`, and `‖Du(z)‖ ≤ M · gradNorm (Hs k) u z` whenever `|aCoord (Hs k) (u z)| ≤ A`. -/
theorem exists_uniform_coordinate_bounds_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ) (A : ℝ) :
    ∃ K : Set (V n), IsCompact K ∧ K ⊆ {y | y ≠ 0} ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k in atTop,
      (∀ y : V n, y ≠ 0 → |aCoord (Hs k) y| ≤ A → y ∈ K) ∧
      ∀ (u : ℂ → V n) (z : ℂ), DifferentiableAt ℝ u z → u z ≠ 0 → |aCoord (Hs k) (u z)| ≤ A →
        ‖fderiv ℝ u z‖ ≤ M * gradNorm (Hs k) u z := by
  first
  | exact _root_.solution H hH Hs hHs hconv A
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
