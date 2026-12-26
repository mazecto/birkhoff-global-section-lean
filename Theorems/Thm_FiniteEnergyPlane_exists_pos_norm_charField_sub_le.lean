import Definitions.Def_FiniteEnergyPlane_DiskFoliation

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- uniform continuity at a compact set -/
private theorem stg_unif {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {G : E → F} (hG : Continuous G) {S : Set E} (hS : IsCompact S)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ x ∈ S, ∀ y, ‖y - x‖ ≤ δ → ‖G y - G x‖ ≤ η := by
  have := hS.uniformContinuousAt_of_continuousAt G (fun a _ => hG.continuousAt) (dist_mem_uniformity hη)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 this
  refine ⟨δ / 2, by positivity, fun x hx y hy => ?_⟩
  have h1 : dist x y < δ := by rw [dist_comm, dist_eq_norm]; linarith
  have h2 : dist (G x) (G y) < η := h h1 hx
  rw [dist_comm, dist_eq_norm] at h2
  exact h2.le

/-- the characteristic field as a function of the 1-jet -/
private noncomputable def stgP (p : V 1 × (ℂ →L[ℝ] V 1)) : ℂ := ⟨liouville p.1 (p.2 Complex.I), -liouville p.1 (p.2 1)⟩

private theorem stgP_smooth : ContDiff ℝ ∞ stgP := by
  have h : ∀ w : ℂ, ContDiff ℝ ∞ fun p : V 1 × (ℂ →L[ℝ] V 1) => liouville p.1 (p.2 w) := fun w => by
    have h1 : ContDiff ℝ ∞ fun p : V 1 × (ℂ →L[ℝ] V 1) => p.2 w := contDiff_snd.clm_apply contDiff_const
    have h2 : ∀ k, ContDiff ℝ ∞ fun p : V 1 × (ℂ →L[ℝ] V 1) => j0 p.1 k := fun k => by
      have : (fun p : V 1 × (ℂ →L[ℝ] V 1) => j0 p.1 k) = fun p => j0 p.1 k := rfl
      unfold j0
      first
        | fun_prop
        | (split_ifs <;> fun_prop)
    unfold liouville omega0 dot
    exact (ContDiff.sum fun k _ => (h2 k).mul (contDiff_pi.1 h1 k)).div_const _
  have : stgP = fun p => (liouville p.1 (p.2 Complex.I)) • (1 : ℂ) + (-(liouville p.1 (p.2 1))) • Complex.I := by
    funext p; apply Complex.ext <;> simp [stgP]
  rw [this]
  exact ((h _).smul contDiff_const).add ((h _).neg.smul contDiff_const)

/-- A smooth function of the 1-jet: `C²`-close maps have `C¹`-close values. -/
private theorem stg_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E × (ℂ →L[ℝ] E) → ℂ) (hP : ContDiff ℝ ∞ P) (e : ℂ → E) (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ e' : ℂ → E, ContDiff ℝ ∞ e' → (∀ m ≤ 2, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
      ∀ z ∈ K, ‖P (e' z, fderiv ℝ e' z) - P (e z, fderiv ℝ e z)‖ ≤ η ∧
        ‖fderiv ℝ (fun z => P (e' z, fderiv ℝ e' z)) z - fderiv ℝ (fun z => P (e z, fderiv ℝ e z)) z‖ ≤ η := by
  let J : (ℂ → E) → ℂ → E × (ℂ →L[ℝ] E) := fun f z => (f z, fderiv ℝ f z)
  have hJ : ∀ {f : ℂ → E}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (J f) := fun hf => hf.prodMk (hf.fderiv_right (by simp))
  obtain ⟨δ₁, hδ₁, H1⟩ := stg_unif hP.continuous (hK.image (hJ he).continuous) hη
  let G : (E × (ℂ →L[ℝ] E)) × (ℂ →L[ℝ] E × (ℂ →L[ℝ] E)) → (ℂ →L[ℝ] ℂ) := fun q => (fderiv ℝ P q.1).comp q.2
  have hG : Continuous G := ((hP.continuous_fderiv (by simp)).comp continuous_fst).clm_comp continuous_snd
  obtain ⟨δ₂, hδ₂, H2⟩ := stg_unif hG (hK.image ((hJ he).continuous.prodMk ((hJ he).continuous_fderiv (by simp)))) hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun e' he' hs z hz => ?_⟩
  set g : ℂ → E := fun w => e' w - e w with hg
  have hgs : ContDiff ℝ ∞ g := he'.sub he
  have hfd : fderiv ℝ g = fun w => fderiv ℝ e' w - fderiv ℝ e w := funext fun w =>
    fderiv_fun_sub (he'.differentiable (by simp) w) (he.differentiable (by simp) w)
  have b0 : ‖g z‖ ≤ min δ₁ δ₂ := by have := hs 0 (by norm_num) z hz; rwa [norm_iteratedFDeriv_zero] at this
  have b1 : ‖fderiv ℝ g z‖ ≤ min δ₁ δ₂ := by have := hs 1 (by norm_num) z hz; rwa [norm_iteratedFDeriv_one] at this
  have b2 : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ min δ₁ δ₂ := by
    have := hs 2 le_rfl z hz
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have hJg : ∀ w, J e' w - J e w = J g w := fun w => by simp only [J, hfd]; rfl
  have c0 : ‖J e' z - J e z‖ ≤ min δ₁ δ₂ := by rw [hJg]; exact max_le b0 b1
  have c1 : ‖fderiv ℝ (J e') z - fderiv ℝ (J e) z‖ ≤ min δ₁ δ₂ := by
    rw [← fderiv_fun_sub ((hJ he').differentiable (by simp) z) ((hJ he).differentiable (by simp) z), funext hJg]
    have h1 : fderiv ℝ (J g) z = (fderiv ℝ g z).prod (fderiv ℝ (fderiv ℝ g) z) :=
      ((hgs.differentiable (by simp) z).hasFDerivAt.prodMk
        ((hgs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt).fderiv
    rw [h1]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans b1) fun v => ?_
    refine max_le ?_ ?_
    · exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
    · exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg _))
  refine ⟨H1 _ ⟨z, hz, rfl⟩ _ (c0.trans (min_le_left _ _)), ?_⟩
  have hd : ∀ {f : ℂ → E}, ContDiff ℝ ∞ f → fderiv ℝ (fun z => P (f z, fderiv ℝ f z)) z = G (J f z, fderiv ℝ (J f) z) := fun {f} hf =>
    fderiv_comp (g := P) (f := J f) z (hP.differentiable (by simp) _) ((hJ hf).differentiable (by simp) z)
  rw [hd he', hd he]
  exact H2 _ ⟨z, hz, rfl⟩ _ ((max_le c0 c1).trans (min_le_right _ _))

/-- `C²`-close maps have `C¹`-close characteristic fields. -/
private theorem stg_close (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' → (∀ m ≤ 2, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
      ∀ z ∈ K, ‖charField e' z - charField e z‖ ≤ η ∧ ‖fderiv ℝ (charField e') z - fderiv ℝ (charField e) z‖ ≤ η :=
  stg_jet stgP stgP_smooth e he K hK η hη

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' → (∀ m ≤ 2, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
      ∀ z ∈ K, ‖charField e' z - charField e z‖ ≤ η ∧ ‖fderiv ℝ (charField e') z - fderiv ℝ (charField e) z‖ ≤ η :=
  stg_close e he K hK η hη

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- The characteristic field depends continuously on the map. On a compact set, maps that are `C²`-close to `e` have characteristic fields that are `C¹`-close to that of `e`. -/
theorem exists_pos_norm_charField_sub_le (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (K : Set ℂ) (hK : IsCompact K) (η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' → (∀ m ≤ 2, ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) →
      ∀ z ∈ K, ‖charField e' z - charField e z‖ ≤ η ∧ ‖fderiv ℝ (charField e') z - fderiv ℝ (charField e) z‖ ≤ η := by
  first
  | exact _root_.solution e he K hK η hη
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
