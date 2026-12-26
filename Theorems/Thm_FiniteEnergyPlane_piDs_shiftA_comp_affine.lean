import Definitions.Def_FiniteEnergyPlane_Fredholm

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem fwb_proj_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (c : ℝ) (hc : 0 < c) (y : V n) (hy : y ≠ 0) : proj H (c • y) = proj H y := by
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 y hy
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  have e2 : ∃ r : ℝ, 0 < r ∧ H (r • (c • y)) = 1 :=
    ⟨r / c, div_pos hr0 hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hr1⟩
  have h1 : scaleToS H y = r := by
    unfold scaleToS
    rw [dif_pos e1]
    exact hru _ (Classical.choose_spec e1)
  have h2 : scaleToS H (c • y) = r / c := by
    unfold scaleToS
    rw [dif_pos e2]
    have hs2 := Classical.choose_spec e2
    have := hru (Classical.choose e2 * c) ⟨mul_pos hs2.1 hc, by rw [← smul_smul]; exact hs2.2⟩
    rw [← this, mul_div_cancel_right₀ _ hc.ne']
  unfold proj
  rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc.ne']

private theorem fwb_liouville_smul {n : ℕ} (x v : V n) (δ : ℝ) :
    liouville x (δ • v) = δ * liouville x v := by
  simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem fwb_piXi_smul {n : ℕ} (H : V n → ℝ) (x v : V n) (δ : ℝ) :
    piXi H x (δ • v) = δ • piXi H x v := by
  simp only [piXi, fwb_liouville_smul, smul_sub, smul_smul]

private theorem fwb_xiCoordC_smul (H : V 1 → ℝ) (x v : V 1) (δ : ℝ) :
    xiCoordC H x (δ • v) = (δ : ℂ) * xiCoordC H x v := by
  apply Complex.ext <;>
  simp [xiCoordC, HryniewiczCriterion.xiCoords, HryniewiczCriterion.omega0, toR4] <;> ring

private theorem piDs_shiftA_comp_affine_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) := by
  set A : ℂ → ℂ := fun w => a + (δ : ℂ) * w with hA
  set g : ℂ → V 1 := fun z => proj H (u z) with hg
  have hAc : Continuous A := continuous_const.add (continuous_const.mul continuous_id)
  have hev : ∀ᶠ y in 𝓝 w, u (A y) ≠ 0 := hAc.continuousAt.eventually hu0
  have heq : (fun y => proj H (shiftA c u (A y))) =ᶠ[𝓝 w] fun y => g (A y) := by
    filter_upwards [hev] with y hy
    exact fwb_proj_smul H hH _ (Real.exp_pos _) _ hy
  have hpt : proj H (shiftA c u (A w)) = g (A w) := heq.self_of_nhds
  have hAd : HasFDerivAt A ((δ : ℂ) • (ContinuousLinearMap.id ℝ ℂ)) w := by
    have h1 : HasFDerivAt (fun y : ℂ => (δ : ℂ) * y) ((δ : ℂ) • ContinuousLinearMap.id ℝ ℂ) w :=
      ((ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := w)).const_smul (δ : ℂ)
    exact h1.const_add a
  have hcomp := HasFDerivAt.comp w (g := g) hd.hasFDerivAt hAd
  have hds : ds (fun y => proj H (shiftA c u (A y))) w = δ • ds g (A w) := by
    unfold ds
    rw [heq.fderiv_eq]
    change fderiv ℝ (g ∘ A) w 1 = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one]
    have key : (δ : ℂ) = δ • (1 : ℂ) := by simp
    exact (congrArg (fderiv ℝ g (A w)) key).trans ((fderiv ℝ g (A w)).map_smul δ 1)
  show xiCoordC H (proj H (shiftA c u (A w)))
      (piXi H (proj H (shiftA c u (A w))) (ds (fun y => proj H (shiftA c u (A y))) w)) = _
  rw [hds, hpt, fwb_piXi_smul, fwb_xiCoordC_smul]
  rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) :=
  piDs_shiftA_comp_affine_aux H hH u c δ a w hu0 hd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The `ξ`-component `π ∂ₛ` (`piDs`, global frame) of a translated and affinely reparametrized map:
if `u` avoids `0` near `a + δ w` and `proj ∘ u` is differentiable at `a + δ w`, then for every
`c ∈ ℝ` the map `w ↦ (c · u)(a + δ w)` satisfies `π ∂ₛ(c · u)(a + δ ·)(w) = δ · π ∂ₛu(a + δ w)`. -/
theorem piDs_shiftA_comp_affine (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V 1)
    (c δ : ℝ) (a w : ℂ) (hu0 : ∀ᶠ y in 𝓝 (a + (δ : ℂ) * w), u y ≠ 0)
    (hd : DifferentiableAt ℝ (fun z => proj H (u z)) (a + (δ : ℂ) * w)) :
    piDs H (fun w => shiftA c u (a + (δ : ℂ) * w)) w = (δ : ℂ) * piDs H u (a + (δ : ℂ) * w) := by
  first
  | exact _root_.solution H hH u c δ a w hu0 hd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
