import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Theorems.Thm_FiniteEnergyPlane_eventually_reeb_notMem_range_fderiv_of_charField_eq_zero
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedDisk_charField_add_of_reeb_notMem_range
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_fderiv_eq_smul_id
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_tendsto_atBot_of_sublevel

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem nel_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : 0 < charTrace e z₀) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧ IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W := by
  have hR := eventually_reeb_notMem_range_fderiv_of_charField_eq_zero H hH e ρ he z₀
    (ball_subset_ball hrρ.le hz₀) h₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hU (isOpen_ball.mem_nhds hz₀)) hR)
  obtain ⟨ε, hε, hF⟩ := exists_embeddedDisk_charField_add_of_reeb_notMem_range H hH e ρ r he hr hrρ
    (closedBall z₀ δ) (isCompact_closedBall _ _) (fun z hz => (hδU hz).1.2) (fun z hz => (hδU hz).2)
  obtain ⟨h, Q, q, hh, hQ, hq, hNc, hNW, hsupp, hhε, hh0, hdh0, hQ0, hpos, hlin⟩ :=
    exists_exact_change_fderiv_eq_smul_id (charField e) (contDiff_charField e he.1) z₀ h₀ htr hdet
      (closedBall z₀ δ) (closedBall_mem_nhds z₀ hδ) ε hε
  obtain ⟨e', he', -, hsame, hchar, -, -⟩ := hF h hh
    (hsupp.trans fun z (hz : Q z < q) => hNW (show Q z ≤ q from le_of_lt hz)) hhε
  have hfun : charField e' = fun z => charField e z + (⟨dt h z, -ds h z⟩ : ℂ) := funext hchar
  rw [← hfun] at hlin
  set τ := charTrace e z₀ with hτ
  have hlin' : fderiv ℝ (charField e') z₀ = (τ / 2) • ContinuousLinearMap.id ℝ ℂ := hlin
  have hco : ((τ / 2) • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).toLinearMap =
      (τ / 2) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := rfl
  have htr' : charTrace e' z₀ = τ := by
    rw [charTrace, hlin', hco, map_smul, LinearMap.trace_id, Complex.finrank_real_complex]
    simp
  have hdet' : charDet e' z₀ = (τ / 2) ^ 2 := by
    rw [charDet, hlin', hco, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex,
      mul_one]
  have h0' : charField e' z₀ = 0 := by
    rw [hchar, h₀]
    apply Complex.ext <;> simp [dt, ds, hdh0]
  have hpos' : ∀ z, Q z ≤ q → z ≠ z₀ → Q z₀ < Q z ∧ 0 < fderiv ℝ Q z (charField e' z) := by
    intro z hz hne
    rw [hchar, hQ0]
    exact ⟨(hpos z hz hne).1, (hpos z hz hne).2.2⟩
  have hτ0 : 0 < τ := htr
  refine ⟨{z | Q z < q}, (isOpen_lt hQ.continuous continuous_const).mem_nhds (by
      show Q z₀ < q; rw [hQ0]; exact hq), fun z hz => (hδU (hNW (show Q z ≤ q from le_of_lt hz))).1.1, e', he',
    fun z hz => ?_, hsame z₀ hh0, fun z hz => ⟨fun h1 => ?_, fun h1 => h1 ▸ h0'⟩,
    ⟨h0', by rw [hdet']; positivity, by rw [hdet', htr']; exact le_of_eq (by ring)⟩,
    by rw [htr']; exact htr, fun z hz => ?_⟩
  · have hz' : z ∉ tsupport h := fun hm => hz (hsupp hm)
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hz'] with y hy
    exact hsame y (image_eq_zero_of_notMem_tsupport hy)
  · by_contra hne
    have := (hpos' z (le_of_lt hz) hne).2
    rw [h1, map_zero] at this
    exact lt_irrefl _ this
  · obtain ⟨σ, h1, h2, h3⟩ := exists_integralCurve_tendsto_atBot_of_sublevel (charField e')
      ((contDiff_charField e' he'.1).of_le (by simp)) Q (hQ.of_le (by simp)) q z₀ hNc h0' hpos' z
      (le_of_lt hz)
    exact ⟨σ, h1, h2, fun t ht => ⟨lt_of_le_of_lt (h3 t ht).1 hz, (h3 t ht).2.hasDerivWithinAt⟩⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : 0 < charTrace e z₀) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧ IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W :=
  nel_main H hH e ρ he r hr hrρ z₀ hz₀ h₀ hdet htr U hU

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Lemma 40. Let `e` embed the disk of radius `ρ` into `S`, let `1 < r < ρ`, and let `z₀` be a
positive elliptic zero of its characteristic field in the disk of radius `r`. In every neighbourhood of `z₀` there
is a neighbourhood `W` of `z₀` and a disk `e'`, embedded on the disk of radius `r` and equal to `e` near every point
off `W` and at `z₀`, for which `z₀` is a positive nicely elliptic zero, the only zero in `W`, and from which all leaves
through `W` issue. -/
theorem exists_disk_nicelyElliptic (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    (z₀ : ℂ) (hz₀ : z₀ ∈ ball (0 : ℂ) r) (h₀ : charField e z₀ = 0) (hdet : 0 < charDet e z₀)
    (htr : 0 < charTrace e z₀) (U : Set ℂ) (hU : U ∈ 𝓝 z₀) :
    ∃ W ∈ 𝓝 z₀, W ⊆ U ∧ ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ W, e' =ᶠ[𝓝 z] e) ∧
      e' z₀ = e z₀ ∧ (∀ z ∈ W, charField e' z = 0 ↔ z = z₀) ∧ IsNicelyEllipticZero e' z₀ ∧
      0 < charTrace e' z₀ ∧ LeavesIssueFrom e' z₀ W := by
  first
  | exact _root_.solution H hH e ρ he r hr hrρ z₀ hz₀ h₀ hdet htr U hU
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
