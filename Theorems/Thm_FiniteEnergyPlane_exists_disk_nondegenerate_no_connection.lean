import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_eventually_exists_embeddedDisk_charField_add
import Theorems.Thm_FiniteEnergyPlane_exists_small_exact_change_zeros_nondegenerate
import Theorems.Thm_FiniteEnergyPlane_omega0_ds_dt_ne_zero_of_charField_eq_zero
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_no_saddle_connection
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem nsc_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r)
    (hfr : ∀ z ∈ frontier U, charField e z ≠ 0) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      (∀ z ∈ U, charField e' z = 0 → charDet e' z ≠ 0) ∧
      ∀ σ : ℝ → ℂ, IsCharCurve e' σ → Set.range σ ⊆ U → charField e' (σ 0) ≠ 0 →
        ∀ z₁ ∈ U, ∀ z₂ ∈ U, charField e' z₁ = 0 → charDet e' z₁ < 0 →
          charField e' z₂ = 0 → charDet e' z₂ < 0 →
          ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  have hUb : Bornology.IsBounded U := isBounded_ball.subset (subset_closure.trans hUr)
  have hUr' : U ⊆ ball 0 r := subset_closure.trans hUr
  -- first change: nondegenerate zeros
  obtain ⟨h, K, hh, hh0, hK, hKU, hhK, H1⟩ := exists_small_exact_change_zeros_nondegenerate
    (charField e) (contDiff_charField e he.1) U hU hUb hfr
  have hr₁ : 1 < (r + ρ) / 2 := by linarith
  have A1 := eventually_exists_embeddedDisk_charField_add H hH e ρ he ((r + ρ) / 2) hr₁
    (by linarith) h hh hh0 K hK (hKU.trans (hUr'.trans (ball_subset_ball (by linarith)))) hhK k (ε / 2)
    (half_pos hε)
  obtain ⟨δ, hδ, A1'⟩ := Metric.eventually_nhds_iff.1 A1
  obtain ⟨c, hc, hcnd⟩ := H1 δ hδ
  obtain ⟨e₁, he₁, hoff₁, hd₁, hch₁⟩ := A1' (by simpa using hc)
  have hfun₁ : charField e₁ = fun z => charField e z + (⟨dt (h c) z, -ds (h c) z⟩ : ℂ) := funext hch₁
  -- second change: no connections
  obtain ⟨g, K', hg, hK', hK'U, hgK', H2⟩ := exists_exact_change_no_saddle_connection
    (charField e₁) (contDiff_charField e₁ he₁.1) U hU hUb (fun z hz => by
      have hzU : z ∉ U := fun h' => hz.2 (hU.interior_eq.symm ▸ h')
      have h1 := hoff₁ z fun h' => hzU (hKU h')
      have h2 : charField e₁ z = charField e z := by
        simp only [charField, ds, dt, h1.fderiv_eq, h1.eq_of_nhds]
      rw [h2]; exact hfr z hz)
    (fun z hz h0 => by rw [hfun₁] at h0 ⊢; exact hcnd z hz h0)
    (fun z hz h0 => by
      rw [charField_div_eq_omega0 e₁ he₁.1 z]
      exact omega0_ds_dt_ne_zero_of_charField_eq_zero H hH e₁ _ he₁ z
        (ball_subset_ball (by linarith) (hUr' hz)) h0)
  have hag : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.1 * g q.2 := contDiff_fst.mul (hg.comp contDiff_snd)
  have A2 := eventually_exists_embeddedDisk_charField_add H hH e₁ ((r + ρ) / 2) he₁ r hr
    (by linarith) (fun (a : ℝ) z => a * g z) hag (fun z => zero_mul _) K' hK' (hK'U.trans hUr')
    (fun a => (closure_mono (fun z (hz : a * g z ≠ 0) (h' : g z = 0) => hz (by rw [h', mul_zero]) :
      Function.support (fun z => a * g z) ⊆ Function.support g)).trans hgK') k (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', A2'⟩ := Metric.eventually_nhds_iff.1 A2
  obtain ⟨a, ha, Ha⟩ := H2 δ' hδ'
  obtain ⟨e₂, he₂, hoff₂, hd₂, hch₂⟩ := A2' (y := a) (by simpa using ha)
  obtain ⟨N1, N2⟩ := Ha (charField e₂) fun z => by
    have hgd : DifferentiableAt ℝ g z := hg.differentiable (by simp) z
    have h1 : fderiv ℝ (fun z => a * g z) z = a • fderiv ℝ g z := fderiv_const_mul hgd a
    rw [hch₂]
    congr 1
    apply Complex.ext <;> simp [ds, dt, h1]
  refine ⟨e₂, he₂, fun z hz => (hoff₂ z fun h' => hz (hK'U h')).trans
    (hoff₁ z fun h' => hz (hKU h')), fun m hm z => ?_, N1, N2⟩
  have c1 : ContDiff ℝ m fun w => e₂ w - e₁ w :=
    (he₂.1.sub he₁.1).of_le (by exact_mod_cast le_top)
  have c2 : ContDiff ℝ m fun w => e₁ w - e w := (he₁.1.sub he.1).of_le (by exact_mod_cast le_top)
  have hs : (fun w => e₂ w - e w) = (fun w => e₂ w - e₁ w) + fun w => e₁ w - e w := by
    funext w; simp
  rw [hs, iteratedFDeriv_add_apply c1.contDiffAt c2.contDiffAt]
  calc _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add (hd₂ m hm z) (hd₁ m hm z))
    _ = ε := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r)
    (hfr : ∀ z ∈ frontier U, charField e z ≠ 0) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      (∀ z ∈ U, charField e' z = 0 → charDet e' z ≠ 0) ∧
      ∀ σ : ℝ → ℂ, IsCharCurve e' σ → Set.range σ ⊆ U → charField e' (σ 0) ≠ 0 →
        ∀ z₁ ∈ U, ∀ z₂ ∈ U, charField e' z₁ = 0 → charDet e' z₁ < 0 →
          charField e' z₂ = 0 → charDet e' z₂ < 0 →
          ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) :=
  nsc_main H hH e ρ he r hr hrρ U hU hUr hfr k ε hε

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Theorem 42 (the part on zeros and connections of saddles). Let `e` embed the disk of radius `ρ` into
`S`, let `1 < r < ρ`, and let `U` be open with closure in the disk of radius `r` and no zero of the
characteristic field on its frontier. Arbitrarily `C^k`-close to `e` there is a disk `e'`, embedded on the disk
of radius `r` and equal to `e` near every point off `U`, whose zeros in `U` are nondegenerate, such that no nonconstant leaf in
`U` joins two hyperbolic zeros in `U` (equal or not). -/
theorem exists_disk_nondegenerate_no_connection (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (U : Set ℂ) (hU : IsOpen U) (hUr : closure U ⊆ ball 0 r)
    (hfr : ∀ z ∈ frontier U, charField e z ≠ 0) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      (∀ z ∈ U, charField e' z = 0 → charDet e' z ≠ 0) ∧
      ∀ σ : ℝ → ℂ, IsCharCurve e' σ → Set.range σ ⊆ U → charField e' (σ 0) ≠ 0 →
        ∀ z₁ ∈ U, ∀ z₂ ∈ U, charField e' z₁ = 0 → charDet e' z₁ < 0 →
          charField e' z₂ = 0 → charDet e' z₂ < 0 →
          ¬ (Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) := by
  first
  | exact _root_.solution H hH e ρ he r hr hrρ U hU hUr hfr k ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
