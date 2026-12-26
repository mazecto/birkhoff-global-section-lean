import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_exists_closedLeafDisk
import Theorems.Thm_FiniteEnergyPlane_exists_disk_round_halfSpace
import Theorems.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_near_elliptic_round
import Theorems.Thm_FiniteEnergyPlane_exists_isClosedLeafDisk_of_charField_eq_smul
import Theorems.Thm_FiniteEnergyPlane_notMem_of_leavesIssueFrom_of_isPeriodicLeaf
import Theorems.Thm_FiniteEnergyPlane_not_isEmbeddedHoloDisk_of_isClosedLeafDisk

section




namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- T from the closed-leaf disk, the round half-space disk and the holomorphic disk near the zero. `A1`: a positive
rescaling of the field keeps a closed-leaf disk. `F`: the family argument on the round sphere. -/
private theorem ncl_T_glue
    (A1 : ∀ (e e' : ℂ → V 1) (g : ℂ → ℝ) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ),
      ContDiff ℝ ∞ e → ContDiff ℝ ∞ e' → ContDiffOn ℝ ∞ g (ball 0 r) →
      (∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧ charField e' z = g z • charField e z) →
      IsClosedLeafDisk e r σ T Ω z₀ → ∃ σ' T', IsClosedLeafDisk e' r σ' T' Ω z₀)
    (A2 : ∀ (e : ℂ → V 1) (z₀ : ℂ) (W : Set ℂ) (σ : ℝ → ℂ) (T : ℝ), ContDiff ℝ ∞ e → charField e z₀ = 0 →
      LeavesIssueFrom e z₀ W → IsPeriodicLeaf e σ T → ¬ ∃ τ, σ τ ∈ W)
    (F : ∀ (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ) (p : V 1) (W : Set ℂ)
      (u : ℂ → V 1), IsEmbeddedDisk roundH e r → IsClosedLeafDisk e r σ T Ω z₀ →
      (∀ z ∈ closure Ω, 0 < dot p (e z)) → W ⊆ Ω →
      IsEmbeddedHoloDisk roundH roundJ e z₀ W u → False)
    (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (σ : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hσ : IsCharCurve e σ)
    (hper : ∀ τ, σ (τ + T) = σ τ) (hσρ : Set.range σ ⊆ ball 0 ρ) : charField e (σ 0) = 0 := by
  have shrink : ∀ (K : Set ℂ) (R : ℝ), IsCompact K → K ⊆ ball 0 R → 1 < R →
      ∃ r, 1 < r ∧ r < R ∧ K ⊆ ball (0 : ℂ) r := by
    intro K R hK hKR hR
    obtain ⟨M, hM1, hM⟩ : ∃ M < R, ∀ z ∈ K, ‖z‖ ≤ M := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, hR, by simp⟩
      · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
        exact ⟨‖z‖, by simpa using hKR hz, fun w hw => hmax hw⟩
    refine ⟨(max 1 M + R) / 2, ?_, ?_, fun z hz => ?_⟩
    · linarith [le_max_left 1 M]
    · linarith [max_lt hR hM1]
    · rw [mem_ball_zero_iff]
      linarith [hM z hz, le_max_right 1 M, max_lt hR hM1]
  by_contra h0
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun τ => (hσ τ).continuousAt
  have hcomp : IsCompact (Set.range σ) := by
    rw [← (show Function.Periodic σ T from hper).image_Icc hT 0]
    exact isCompact_Icc.image hcont
  obtain ⟨r, h1, h2, h3⟩ := shrink _ _ hcomp hσρ he.2.1
  obtain ⟨e₁, hi, -, hinj, σ₁, T₁, Ω, z₀, hD⟩ := exists_closedLeafDisk H hH e ρ
    ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.2⟩ r h1 h2 σ T ⟨hT, h0, hσ, hper⟩ h3
    Set.univ isOpen_univ (Set.subset_univ _)
  have he₁ : IsEmbeddedDisk H e₁ r := ⟨hi.1, hi.2.1, hi.2.2.1, hinj he.2.2.2.1, hi.2.2.2⟩
  have hΩc : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
      (hD.2.2.2.1.trans ball_subset_closedBall)
  obtain ⟨s, g1, g2, g3⟩ := shrink _ _ hΩc hD.2.2.2.1 h1
  obtain ⟨e₂, g, p, he₂, hg, hg', -, hp⟩ := exists_disk_round_halfSpace H hH e₁ r he₁ s g1 g2
  have hD' : IsClosedLeafDisk e₁ s σ₁ T₁ Ω z₀ :=
    ⟨hD.1, hD.2.1, hD.2.2.1, g3, hD.2.2.2.2⟩
  obtain ⟨σ₂, T₂, hD₂⟩ := A1 e₁ e₂ g s σ₁ T₁ Ω z₀ he₁.1 he₂.1 hg hg' hD'
  obtain ⟨s', k1, k2, k3⟩ := shrink _ _ hΩc g3 g1
  obtain ⟨hz₀, hzero, hnice, htr, hno⟩ := hD₂.2.2.2.2.2
  -- margin for the half-space
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ v : V 1, |dot p v| ≤ M * ‖v‖ := by
    refine ⟨(∑ k, |p k|) + 1, by positivity, fun v => ?_⟩
    unfold dot
    calc |∑ k, p k * v k| ≤ ∑ k, |p k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |p k| * ‖v‖ := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)
      _ = (∑ k, |p k|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by nlinarith [norm_nonneg v]
  obtain ⟨W, hW, hWΩ, e₃, he₃, hoff, -, hclose, hz3, hn3, ht3, hleaf, u, hu⟩ :=
    exists_embeddedHoloDisk_near_elliptic_round e₂ s he₂ s' k1 k2 z₀ (k3 (subset_closure hz₀))
      hnice.1 hnice.2.1 htr Ω (hD₂.2.1.mem_nhds hz₀) (1 / (4 * M)) (by positivity)
  have hchar : ∀ z ∉ W, charField e₃ z = charField e₂ z := by
    intro z hz
    unfold charField ds dt
    rw [(hoff z hz).fderiv_eq, (hoff z hz).self_of_nhds]
  have hfrΩ : ∀ τ, σ₂ τ ∉ W := by
    intro τ hτ
    have hf : σ₂ τ ∈ frontier Ω := by rw [hD₂.2.2.2.2.1]; exact ⟨τ, rfl⟩
    rw [hD₂.2.1.frontier_eq] at hf
    exact hf.2 (hWΩ hτ)
  have hper₃ : IsPeriodicLeaf e₃ σ₂ T₂ := by
    refine ⟨hD₂.1.1, ?_, fun τ => ?_, hD₂.1.2.2.2⟩
    · rw [hchar _ (hfrΩ 0)]; exact hD₂.1.2.1
    · rw [hchar _ (hfrΩ τ)]; exact hD₂.1.2.2.1 τ
  have hD₃ : IsClosedLeafDisk e₃ s' σ₂ T₂ Ω z₀ := by
    refine ⟨hper₃, hD₂.2.1, hD₂.2.2.1, k3, hD₂.2.2.2.2.1, hz₀, fun z hz => ?_, hn3, ht3, ?_⟩
    · by_cases hzW : z ∈ W
      · exact hz3 z hzW
      · rw [hchar z hzW]; exact hzero z hz
    · intro σ' T' hσ' hr
      by_cases hmeet : ∃ τ, σ' τ ∈ W
      · exact A2 e₃ z₀ W σ' T' he₃.1 hn3.1 hleaf hσ' hmeet
      · push Not at hmeet
        exact hno σ' T' ⟨hσ'.1, by rw [← hchar _ (hmeet 0)]; exact hσ'.2.1,
          fun τ => by rw [← hchar _ (hmeet τ)]; exact hσ'.2.2.1 τ, hσ'.2.2.2⟩ hr
  refine F e₃ s' σ₂ T₂ Ω z₀ p W u he₃ hD₃ (fun z hz => ?_) hWΩ hu
  have q1 := hp z (g3 hz)
  have q2 : dot p (e₃ z) = dot p (e₂ z) + dot p (e₃ z - e₂ z) := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
  have q3 := hM (e₃ z - e₂ z)
  have q4 : M * ‖e₃ z - e₂ z‖ ≤ 1 / 4 := by
    calc M * ‖e₃ z - e₂ z‖ ≤ M * (1 / (4 * M)) := mul_le_mul_of_nonneg_left (hclose z) hM0.le
      _ = 1 / 4 := by field_simp
  linarith [(abs_le.1 q3).1]

end FiniteEnergyPlane

namespace FiniteEnergyPlane
open Metric Set
open scoped ContDiff

private theorem ncl_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (σ : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hσ : IsCharCurve e σ)
    (hper : ∀ τ, σ (τ + T) = σ τ) (hσρ : Set.range σ ⊆ ball 0 ρ) : charField e (σ 0) = 0 := by
  refine ncl_T_glue exists_isClosedLeafDisk_of_charField_eq_smul notMem_of_leavesIssueFrom_of_isPeriodicLeaf
    (fun e r σ T Ω z₀ p W u he hD hp hW hu => ?_) H hH e ρ he σ T hT hσ hper hσρ
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, c, h₆, h₇⟩, h₈⟩ := hu
  exact not_isEmbeddedHoloDisk_of_isClosedLeafDisk e r σ T Ω z₀ p u he hD hp
    ⟨⟨h₁, h₂, h₃, h₄, h₅, c, fun t => ⟨hW (h₆ t).1, (h₆ t).2⟩, h₇⟩, h₈⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (σ : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hσ : IsCharCurve e σ)
    (hper : ∀ τ, σ (τ + T) = σ τ) (hσρ : Set.range σ ⊆ ball 0 ρ) : charField e (σ 0) = 0 :=
  ncl_main H hH e ρ he σ T hT hσ hper hσρ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Bennequin (1983); Hofer (1993), Theorem 5, for strictly star-shaped levels of `ℝ⁴`. The characteristic field of an
embedded disk in `S` has no nonconstant periodic integral curve. -/
theorem charField_eq_zero_of_periodic (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (σ : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hσ : IsCharCurve e σ)
    (hper : ∀ τ, σ (τ + T) = σ τ) (hσρ : Set.range σ ⊆ ball 0 ρ) : charField e (σ 0) = 0 := by
  first
  | exact _root_.solution H hH e ρ he σ T hT hσ hper hσρ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
