import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Mathlib

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

namespace UEDC

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map continuous near a compact set is uniformly close to its values on the set. -/
private lemma unif_near {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) {f : E → F}
    (hf : ContinuousOn f O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ K, ∀ z, ‖z - y‖ < δ → ‖f z - f y‖ < ε := by
  have h := hK.uniformContinuousAt_of_continuousAt f
    (fun a ha => hf.continuousAt (hO.mem_nhds (hKO ha))) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨δ, hδ, fun y hy z hz => ?_⟩
  have := h (a := y) (b := z) (by rwa [dist_comm, dist_eq_norm]) hy
  simpa [dist_comm, dist_eq_norm, norm_sub_rev] using this

private lemma bdd_near {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) {f : E → F}
    (hf : ContinuousOn f O) : ∃ δ > 0, ∃ M > 0, ∀ y ∈ K, ∀ z, ‖z - y‖ < δ → ‖f z‖ ≤ M := by
  obtain ⟨δ, hδ, h⟩ := unif_near hO hK hKO hf one_pos
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.mono hKO)
  refine ⟨δ, hδ, |M| + 1, by positivity, fun y hy z hz => ?_⟩
  have h1 := (h y hy z hz).le
  have h2 := hM y hy
  have h3 := norm_le_insert' (f z) (f y)
  linarith [le_abs_self M]

private lemma mem_near {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ δ > 0, ∀ y ∈ K, ∀ z, ‖z - y‖ < δ → z ∈ O := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hO hKO
  exact ⟨δ, hδ, fun y hy z hz => h (mem_thickening_iff.2 ⟨y, hy, by rwa [dist_eq_norm]⟩)⟩

private lemma iter2_eq (g : ℝ × ℝ → F) (q : ℝ × ℝ) (hg : ContDiffAt ℝ ∞ g q) :
    iteratedFDeriv ℝ 2 g q (fun _ => (1, 0)) =
      fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) q (1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

end UEDC

namespace FiniteEnergyPlane

open UEDC

private theorem slice_derivs_comp_tendsto_zero_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Set E) (hO : IsOpen O) (Ψ : E → F)
    (hΨ : ContDiffOn ℝ ∞ Ψ O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (W : ℝ × ℝ → E) (s₀ : ℝ) (hW : ContDiffOn ℝ ∞ W (Set.Ioi s₀ ×ˢ Set.univ))
    (G : ℝ → ℝ → E) (hG : ∀ c t, G c t ∈ K)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖W (s, t) - G c t‖ ≤ ε)
    (hds : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 W (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 W (s, t) (fun _ => (1, 0))‖ ≤ ε) :
    (∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖Ψ (W (s, t)) - Ψ (G c t)‖ ≤ ε) ∧
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε := by
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := unif_near hO hK hKO hΨ.continuousOn hε
    obtain ⟨s₁, hs₁⟩ := hclose (δ / 2) (by positivity)
    refine ⟨s₁, fun s hs => ?_⟩
    obtain ⟨c, hc⟩ := hs₁ s hs
    exact ⟨c, fun t => (h _ (hG c t) _ (lt_of_le_of_lt (hc t) (by linarith))).le⟩
  intro ε hε
  have hΨ1 : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) O := hΨ.fderiv_of_isOpen hO (by simp)
  have hΨ2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ Ψ)) O := hΨ1.fderiv_of_isOpen hO (by simp)
  obtain ⟨δ0, hδ0, h0⟩ := mem_near hO hK hKO
  obtain ⟨δ1, hδ1, M1, hM1, h1⟩ := bdd_near hO hK hKO hΨ1.continuousOn
  obtain ⟨δ2, hδ2, M2, hM2, h2⟩ := bdd_near hO hK hKO hΨ2.continuousOn
  set δ := min δ0 (min δ1 δ2)
  have hδ : 0 < δ := by positivity
  obtain ⟨s₁, hs₁⟩ := hclose (δ / 2) (by positivity)
  set η := min 1 (ε / (M1 + M2))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : (M1 + M2) * η ≤ ε := by
    have := min_le_right 1 (ε / (M1 + M2))
    calc (M1 + M2) * η ≤ (M1 + M2) * (ε / (M1 + M2)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨s₂, hs₂⟩ := hds η hη
  refine ⟨max (max s₁ s₂) (s₀ + 1), fun s hs t => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hs2 : s₂ ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hs0 : s₀ < s := by linarith [(le_max_right _ _).trans hs]
  obtain ⟨c, hc⟩ := hs₁ s hs1
  have hlt : ‖W (s, t) - G c t‖ < δ := lt_of_le_of_lt (hc t) (by linarith)
  have hWO : W (s, t) ∈ O := h0 _ (hG c t) _ (hlt.trans_le (min_le_left _ _))
  have b1 := h1 _ (hG c t) _ (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have b2 := h2 _ (hG c t) _ (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨d1, d2⟩ := hs₂ s hs2 t
  have hPo : IsOpen (Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hp : (s, t) ∈ Set.Ioi s₀ ×ˢ (Set.univ : Set ℝ) := Set.mk_mem_prod hs0 (Set.mem_univ t)
  have hWat : ContDiffAt ℝ ∞ W (s, t) := hW.contDiffAt (hPo.mem_nhds hp)
  have hW1 : ContDiffAt ℝ ∞ (fderiv ℝ W) (s, t) := hWat.fderiv_right (by simp)
  have hΨat : ContDiffAt ℝ ∞ Ψ (W (s, t)) := hΨ.contDiffAt (hO.mem_nhds hWO)
  have hΨ1at : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) (W (s, t)) := hΨ1.contDiffAt (hO.mem_nhds hWO)
  rw [iteratedFDeriv_one_apply] at d1
  rw [iter2_eq W _ hWat] at d2
  have hcomp : ContDiffAt ℝ ∞ (fun p => Ψ (W p)) (s, t) := hΨat.comp (s, t) hWat
  have hchain : ∀ᶠ q in 𝓝 (s, t), fderiv ℝ (fun p => Ψ (W p)) q (1, 0) =
      fderiv ℝ Ψ (W q) (fderiv ℝ W q (1, 0)) := by
    filter_upwards [hPo.mem_nhds hp, hWat.continuousAt.preimage_mem_nhds (hO.mem_nhds hWO)] with q hq hqO
    have e1 : DifferentiableAt ℝ W q := (hW.contDiffAt (hPo.mem_nhds hq)).differentiableAt (by simp)
    have e2 : DifferentiableAt ℝ Ψ (W q) :=
      (hΨ.contDiffAt (hO.mem_nhds hqO)).differentiableAt (by simp)
    have := fderiv_comp q e2 e1
    rw [show (fun p => Ψ (W p)) = Ψ ∘ W from rfl, this]; rfl
  constructor
  · rw [iteratedFDeriv_one_apply, hchain.self_of_nhds]
    calc _ ≤ ‖fderiv ℝ Ψ (W (s, t))‖ * ‖fderiv ℝ W (s, t) (1, 0)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M1 * η := by gcongr
      _ ≤ (M1 + M2) * η := by nlinarith
      _ ≤ ε := hη2
  · rw [iter2_eq _ _ hcomp, Filter.EventuallyEq.fderiv_eq hchain]
    have e1 : DifferentiableAt ℝ (fun q => fderiv ℝ Ψ (W q)) (s, t) :=
      (hΨ1at.comp (s, t) hWat).differentiableAt (by simp)
    have e2 : DifferentiableAt ℝ (fun q => fderiv ℝ W q (1, 0)) (s, t) :=
      (hW1.clm_apply contDiffAt_const).differentiableAt (by simp)
    have e3 : fderiv ℝ (fun q => fderiv ℝ Ψ (W q)) (s, t) =
        (fderiv ℝ (fderiv ℝ Ψ) (W (s, t))).comp (fderiv ℝ W (s, t)) :=
      fderiv_comp (s, t) (hΨ1at.differentiableAt (by simp)) (hWat.differentiableAt (by simp))
    rw [fderiv_clm_apply e1 e2, e3]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ ‖fderiv ℝ Ψ (W (s, t))‖ * ‖fderiv ℝ (fun q => fderiv ℝ W q (1, 0)) (s, t) (1, 0)‖ +
          ‖fderiv ℝ (fderiv ℝ Ψ) (W (s, t))‖ * ‖fderiv ℝ W (s, t) (1, 0)‖ *
            ‖fderiv ℝ W (s, t) (1, 0)‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm₂ _ _ _)
      _ ≤ M1 * η + M2 * η * η := by gcongr
      _ ≤ (M1 + M2) * η := by nlinarith [mul_pos hM2 hη]
      _ ≤ ε := hη2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Set E) (hO : IsOpen O) (Ψ : E → F)
    (hΨ : ContDiffOn ℝ ∞ Ψ O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (W : ℝ × ℝ → E) (s₀ : ℝ) (hW : ContDiffOn ℝ ∞ W (Set.Ioi s₀ ×ˢ Set.univ))
    (G : ℝ → ℝ → E) (hG : ∀ c t, G c t ∈ K)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖W (s, t) - G c t‖ ≤ ε)
    (hds : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 W (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 W (s, t) (fun _ => (1, 0))‖ ≤ ε) :
    (∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖Ψ (W (s, t)) - Ψ (G c t)‖ ≤ ε) ∧
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε :=
  slice_derivs_comp_tendsto_zero_aux O hO Ψ hΨ K hK hKO W s₀ hW G hG hclose hds

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `Ψ` be smooth on an open set `O`, let `K ⊆ O` be compact, and let `W` be a smooth map on a
half-plane `s > s₀`. Suppose that for every `ε > 0` and all large `s` the slice `W(s, ·)` is
uniformly `ε`-close to one of the maps `G c` with values in `K` (`c` may depend on `s`), and that
the first two `s`-derivatives of `W` tend to `0` uniformly. Then the slices of `Ψ ∘ W` are uniformly
close to the maps `Ψ ∘ G c` in the same sense, and the first two `s`-derivatives of `Ψ ∘ W` tend to
`0` uniformly. -/
theorem slice_derivs_comp_tendsto_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Set E) (hO : IsOpen O) (Ψ : E → F)
    (hΨ : ContDiffOn ℝ ∞ Ψ O) (K : Set E) (hK : IsCompact K) (hKO : K ⊆ O)
    (W : ℝ × ℝ → E) (s₀ : ℝ) (hW : ContDiffOn ℝ ∞ W (Set.Ioi s₀ ×ˢ Set.univ))
    (G : ℝ → ℝ → E) (hG : ∀ c t, G c t ∈ K)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖W (s, t) - G c t‖ ≤ ε)
    (hds : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 W (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 W (s, t) (fun _ => (1, 0))‖ ≤ ε) :
    (∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖Ψ (W (s, t)) - Ψ (G c t)‖ ≤ ε) ∧
    ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ 1 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ 2 (fun p => Ψ (W p)) (s, t) (fun _ => (1, 0))‖ ≤ ε := by
  first
  | exact _root_.solution O hO Ψ hΨ K hK hKO W s₀ hW G hG hclose hds
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
