import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_bounded_off_finite_of_concentration
import Theorems.Thm_FiniteEnergyPlane_exists_bubble_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto
import Theorems.Thm_JHolomorphic_eventually_bounded_of_fderiv_bounded

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Radial scaling in the symplectization: `proj` is invariant and `a` shifts by `log c / 2`. -/
private theorem proj_aCoord_smul_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (c : ℝ) (hc : 0 < c) (y : V n) (hy : y ≠ 0) :
    proj H (c • y) = proj H y ∧ aCoord H (c • y) = aCoord H y + Real.log c / 2 := by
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
  refine ⟨?_, ?_⟩
  · unfold proj
    rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc.ne']
  · unfold aCoord
    rw [h1, h2, Real.log_div hr0.ne' hc.ne']
    ring

private theorem lh_smul {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (U : Set ℂ) (hU : IsOpen U)
    (u : ℂ → V n) (hu : IsFiniteEnergyCurve H J U u) (c : ℝ) (hc : 0 < c) :
    IsFiniteEnergyCurve H J U (fun z => c • u z) ∧
      (∀ z ∈ U, proj H (c • u z) = proj H (u z)) ∧
      (∀ z ∈ U, aCoord H (c • u z) = aCoord H (u z) + Real.log c / 2) ∧
      (∀ z ∈ U, gradNorm H (fun z => c • u z) z = gradNorm H u z) ∧
      (energy H U (fun z => c • u z) = energy H U u) ∧
      dlambdaEnergy H U (fun z => c • u z) = dlambdaEnergy H U u := by
  have hres := rescale_isFiniteEnergyCurve H hH J hJ U hU u hu 0 1 one_pos c hc
  have e1 : (fun w : ℂ => (0 : ℂ) + (1 : ℝ) • w) = id := by funext w; simp
  simp only [zero_add, one_smul, Set.setOf_mem_eq] at hres
  obtain ⟨h1, h2, h3, h4⟩ := hres
  refine ⟨h1, fun z hz => (proj_aCoord_smul_aux H hH c hc _ (hu.2.1 z hz)).1, h2, ?_, ?_, ?_⟩
  · intro z hz
    have := h3 z hz
    simpa using this
  · exact (h4 U subset_rfl hU.measurableSet).1
  · exact (h4 U subset_rfl hU.measurableSet).2

private theorem ca_dlambda_le {n : ℕ} (H : V n → ℝ) (U : Set ℂ) (u : ℂ → V n) : dlambdaEnergy H U u ≤ energy H U u := by
  have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
    ∫⁻ z in U, ENNReal.ofReal (energyDensity H φ u z)) _ hadm)
  simp [dlambdaEnergy, energyDensity, dlambdaDensity]

private theorem ca_off {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C γ : ℝ) (hγ : 0 < γ) (hγC : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C)
    (hext : ∀ k, dlambdaEnergy (Hs k) {z | 1 < ‖z‖} (u k) ≤ ENNReal.ofReal γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (∀ z ∈ Γ, ‖z‖ ≤ 1) ∧
      (∀ Kc : Set ℂ, Kc ⊆ (↑Γ)ᶜ → IsCompact Kc →
        ∃ M : ℝ, ∀ k, ∀ z ∈ Kc, gradNorm (Hs (φ k)) (u (φ k)) z ≤ M) ∧
      ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm (Hs (φ k)) (u (φ k)) (ζ k)) atTop atTop := by
  classical
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hdl : ∀ k, dlambdaEnergy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C' := fun k =>
    (ca_dlambda_le _ _ _).trans ((hE k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  set g : ℕ → ℂ → ℝ := fun k => gradNorm (Hs k) (u k) with hgdef
  set f : ℕ → ℂ → ℝ≥0∞ := fun k z => ENNReal.ofReal (dlambdaDensity (Hs k) (u k) z) with hfdef
  have hg : ∀ k, Continuous (g k) := by
    intro k
    obtain ⟨hsm, hne, -, -⟩ := hu k
    obtain ⟨-, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn _ (hHs k) _ (hJs k)
    have ha : ContDiff ℝ ∞ (fun z => aCoord (Hs k) (u k z)) :=
      contDiffOn_univ.1 (haCs.comp hsm (fun z hz => hne z hz))
    have hp : ContDiff ℝ ∞ (fun z => proj (Hs k) (u k z)) :=
      contDiffOn_univ.1 (hprojs.comp hsm (fun z hz => hne z hz))
    exact (ha.continuous_fderiv (by simp)).norm.add (hp.continuous_fderiv (by simp)).norm
  have hT : ∀ k, ∫⁻ z, f k z ≤ ENNReal.ofReal C' := fun k => by
    have h := hdl k
    simp only [dlambdaEnergy, Measure.restrict_univ] at h
    exact h
  have hQ : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (ζ : ℕ → ℂ) (z : ℂ), Tendsto ζ atTop (𝓝 z) →
      Tendsto (fun k => g (ψ k) (ζ k)) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < ∫⁻ w in ball z δ, f (ψ (φ j)) w := by
    intro ψ hψ ζ z hζ hb
    have hψt := hψ.tendsto_atTop
    obtain ⟨φ, hφ, z', r, Q, hzz, hr, hr0, -, hQC, hlim⟩ := exists_bubble_of_level_tendsto H hH (fun k => Hs (ψ k))
      (fun _ => hHs _) (fun K hK hKc m u hu => hψt.eventually (hconv K hK hKc m u hu)) J hJ (fun k => Js (ψ k)) (fun _ => hJs _)
      (fun K hK hKc m u hu => hψt.eventually (hJconv K hK hKc m u hu)) (fun _ => Set.univ) (fun _ => isOpen_univ)
      (fun k => u (ψ k)) (fun k => hu _) C (fun k => hE _) ζ 1 one_pos (fun _ => Set.subset_univ _) hb
    have hγQ : ENNReal.ofReal γ < ENNReal.ofReal Q.T :=
      (ENNReal.ofReal_lt_ofReal_iff Q.T_pos).2 (hγC Q hQC)
    have hfr : ∃ᶠ j in atTop, ENNReal.ofReal γ <
        dlambdaEnergy (Hs (ψ (φ j))) (ball (z' j) (r j)) (u (ψ (φ j))) :=
      frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le hγQ hlim)
    obtain ⟨θ, hθ, hθγ⟩ := extraction_of_frequently_atTop hfr
    refine ⟨φ ∘ θ, hφ.comp hθ, fun δ hδ => ?_⟩
    have hθt := hθ.tendsto_atTop
    have hφt := hφ.tendsto_atTop
    have hz'z : Tendsto z' atTop (𝓝 z) := by
      have h1 : Tendsto (fun j => ζ (φ j)) atTop (𝓝 z) := hζ.comp hφt
      rw [Metric.tendsto_atTop] at h1 ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hzz) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun j hj => ?_⟩
      have h3 := hN₁ j ((le_max_left _ _).trans hj)
      have h4 := hN₂ j ((le_max_right _ _).trans hj)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h4
      have h5 : dist (z' j) (ζ (φ j)) < ε / 2 := by rwa [dist_comm, dist_eq_norm]
      have := dist_triangle (z' j) (ζ (φ j)) z
      linarith
    have hsmall : ∀ᶠ j in atTop, ball (z' j) (r j) ⊆ ball z δ := by
      have e1 := (Metric.tendsto_nhds.1 hz'z) (δ / 2) (half_pos hδ)
      have e2 := (Metric.tendsto_nhds.1 hr0) (δ / 2) (half_pos hδ)
      filter_upwards [e1, e2] with j h1 h2
      refine ball_subset_ball' ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr j)] at h2
      linarith
    filter_upwards [hθt.eventually hsmall] with j hj
    exact lt_of_lt_of_le (hθγ j) (lintegral_mono_set hj)
  obtain ⟨φ, hφ, Γ, hcard, hbd, hpts⟩ := exists_subseq_bounded_off_finite_of_concentration g hg f
    C' γ hγ hC0 hT hQ
  refine ⟨φ, hφ, Γ, ?_, hbd, fun z hz => (hpts z hz).1⟩
  intro z hz
  by_contra hcon
  push_neg at hcon
  obtain ⟨j, hj⟩ := ((hpts z hz).2 (‖z‖ - 1) (by linarith)).exists
  have hsub : ball z (‖z‖ - 1) ⊆ {w : ℂ | 1 < ‖w‖} := by
    intro w hw
    have h1 : dist w z < ‖z‖ - 1 := hw
    have h2 := norm_sub_norm_le z w
    rw [← dist_eq_norm, dist_comm] at h2
    simp only [Set.mem_setOf_eq]
    linarith
  have h3 : ∫⁻ w in ball z (‖z‖ - 1), f (φ j) w ≤ ENNReal.ofReal γ := by
    have h4 := hext (φ j)
    refine (lintegral_mono_set hsub).trans ?_
    exact h4
  exact absurd hj (not_lt.2 h3)

private theorem exists_subseq_tendstoCInftyLocOn_of_level_tendsto_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C γ : ℝ) (hγ : 0 < γ) (hγC : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C)
    (hext : ∀ k, dlambdaEnergy (Hs k) {z | 1 < ‖z‖} (u k) ≤ ENNReal.ofReal γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (∀ z ∈ Γ, ‖z‖ ≤ 1) ∧ ∃ w : ℂ → V n,
      IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧ energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn
        (fun k z => Real.exp (-(2 * aCoord (Hs (φ k)) (u (φ k) 2))) • u (φ k) z) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm (Hs (φ k)) (u (φ k)) (ζ k)) atTop atTop := by
  classical
  obtain ⟨φ, hφ, Γ, hΓ, hgrad, hblow⟩ := ca_off H hH Hs hHs hconv J hJ Js hJs hJconv C γ hγ hγC u hu hE hext
  have hφt := hφ.tendsto_atTop
  set U : Set ℂ := (↑Γ)ᶜ with hUdef
  have hUo : IsOpen U := Γ.finite_toSet.isClosed.isOpen_compl
  have hUc : IsPreconnected U :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank (by simp) Γ.countable_toSet).isConnected.isPreconnected
  have h2U : (2 : ℂ) ∈ U := fun h => by
    have := hΓ 2 (Finset.mem_coe.1 h)
    norm_num at this
  set v : ℕ → ℂ → V n := fun k => u (φ k) with hv
  set c : ℕ → ℝ := fun k => Real.exp (-(2 * aCoord (Hs (φ k)) (v k 2))) with hc
  have hcpos : ∀ k, 0 < c k := fun k => Real.exp_pos _
  set sv : ℕ → ℂ → V n := fun k z => c k • v k z with hsv
  have hsm := fun k => lh_smul (Hs (φ k)) (hHs _) (Js (φ k)) (hJs _) Set.univ isOpen_univ (v k) (hu _) (c k) (hcpos k)
  have ha : ∀ k, ∀ z, aCoord (Hs (φ k)) (sv k z) = aCoord (Hs (φ k)) (v k z) - aCoord (Hs (φ k)) (v k 2) := fun k z => by
    have := (hsm k).2.2.1 z trivial
    simp only [hsv]
    rw [this, hc, Real.log_exp]
    ring
  have hdiff : ∀ k z, DifferentiableAt ℝ (fun z => aCoord (Hs (φ k)) (sv k z)) z := fun k z =>
    DifferentiableAt.comp (g := aCoord (Hs (φ k))) (f := sv k) z
      ((contDiffAt_aCoord_proj _ (hHs _) _ ((hsm k).1.2.1 z trivial)).1.differentiableAt (by simp))
      (((hsm k).1.1.contDiffAt Filter.univ_mem).differentiableAt (by simp))
  have hAbd := JHolomorphic.eventually_bounded_of_fderiv_bounded U hUo hUc (fun k z => aCoord (Hs (φ k)) (sv k z)) 2 h2U
    ⟨0, Eventually.of_forall fun k => by rw [ha k 2, sub_self, norm_zero]⟩
    (fun Kc hKc hKcc => by
      obtain ⟨M, hM⟩ := hgrad Kc hKc hKcc
      refine ⟨M, Eventually.of_forall fun k z hz => ⟨hdiff k z, ?_⟩⟩
      have h1 : gradNorm (Hs (φ k)) (sv k) z ≤ M := by rw [(hsm k).2.2.2.1 z trivial]; exact hM k z hz
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans h1)
  have hEsv : ∀ k, energy (Hs (φ k)) Set.univ (sv k) ≤ ENNReal.ofReal C := fun k => by
    rw [(hsm k).2.2.2.2.1]; exact hE _
  obtain ⟨ψ, hψ, w, hw, hEw, hwc⟩ := exists_subseq_tendstoCInftyLocOn_of_gradNorm_le_of_level_tendsto H hH
    (fun k => Hs (φ k)) (fun _ => hHs _) (fun K hK hKc m u hu => hφt.eventually (hconv K hK hKc m u hu)) J hJ
    (fun k => Js (φ k)) (fun _ => hJs _) (fun K hK hKc m u hu => hφt.eventually (hJconv K hK hKc m u hu)) U hUo
    (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ _ _ => Eventually.of_forall fun _ => Set.subset_univ _) sv
    (fun k => (hsm k).1) C hEsv (fun K hK hKc => by
      obtain ⟨A, hA⟩ := hAbd K hK hKc
      obtain ⟨M, hM⟩ := hgrad K hK hKc
      refine ⟨max A M, ?_⟩
      filter_upwards [hA] with k hk z hz
      refine ⟨(hk z hz).trans (le_max_left _ _), ?_⟩
      rw [(hsm k).2.2.2.1 z trivial]
      exact (hM k z hz).trans (le_max_right _ _))
  refine ⟨fun k => φ (ψ k), hφ.comp hψ, Γ, hΓ, w, hw, hEw, hwc, fun z hz => ?_⟩
  obtain ⟨ζ, h1, h2⟩ := hblow z hz
  exact ⟨fun k => ζ (ψ k), h1.comp hψ.tendsto_atTop, h2.comp hψ.tendsto_atTop⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C γ : ℝ) (hγ : 0 < γ) (hγC : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C)
    (hext : ∀ k, dlambdaEnergy (Hs k) {z | 1 < ‖z‖} (u k) ≤ ENNReal.ofReal γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (∀ z ∈ Γ, ‖z‖ ≤ 1) ∧ ∃ w : ℂ → V n,
      IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧ energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn
        (fun k z => Real.exp (-(2 * aCoord (Hs (φ k)) (u (φ k) 2))) • u (φ k) z) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm (Hs (φ k)) (u (φ k)) (ζ k)) atTop atTop :=
  exists_subseq_tendstoCInftyLocOn_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv C γ hγ hγC u hu hE hext

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Compactness off a finite set for planes in converging symplectizations (Hryniewicz (2014), § 3.3). Let `Hs k → H` and
`Js k → J` in `C^∞_loc`, with strictly star-shaped levels and compatible structures. Let `u k` be finite-energy planes for
`(Hs k, Js k)` of energy at most `C` and `dλ`-energy at most `γ` outside the closed unit disk, where `γ > 0` is smaller than every
period at most `C` of `H`. Then a subsequence, translated so that its coordinate `a` vanishes at `2`, converges in `C^∞_loc` off a
finite subset `Γ` of the closed unit disk to a finite-energy curve for `(H, J)` of energy at most `C`, and the gradients blow up
at every point of `Γ`. -/
theorem exists_subseq_tendstoCInftyLocOn_of_level_tendsto {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V n → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V n → V n →L[ℝ] V n) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (C γ : ℝ) (hγ : 0 < γ) (hγC : ∀ Q : ReebOrbit H, Q.T ≤ C → γ < Q.T)
    (u : ℕ → ℂ → V n) (hu : ∀ k, IsFiniteEnergyCurve (Hs k) (Js k) Set.univ (u k))
    (hE : ∀ k, energy (Hs k) Set.univ (u k) ≤ ENNReal.ofReal C)
    (hext : ∀ k, dlambdaEnergy (Hs k) {z | 1 < ‖z‖} (u k) ≤ ENNReal.ofReal γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : Finset ℂ, (∀ z ∈ Γ, ‖z‖ ≤ 1) ∧ ∃ w : ℂ → V n,
      IsFiniteEnergyCurve H J (↑Γ)ᶜ w ∧ energy H (↑Γ)ᶜ w ≤ ENNReal.ofReal C ∧
      JHolomorphic.TendstoCInftyLocOn
        (fun k z => Real.exp (-(2 * aCoord (Hs (φ k)) (u (φ k) 2))) • u (φ k) z) w (↑Γ)ᶜ ∧
      ∀ z ∈ Γ, ∃ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 z) ∧
        Tendsto (fun k => gradNorm (Hs (φ k)) (u (φ k)) (ζ k)) atTop atTop := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv C γ hγ hγC u hu hE hext
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
