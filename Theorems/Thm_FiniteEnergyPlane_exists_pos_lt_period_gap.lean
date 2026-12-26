import Definitions.Def_FiniteEnergyPlane_Compactness
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_families_finite

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem exists_pos_lt_period_gap_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (T : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ T → Q.IsNondegenerate) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ Q : ReebOrbit H, Q.T ≤ T → γ < Q.T) ∧
      ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ T → Q₂.T ≤ T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T| := by
  obtain ⟨N, Q, δ, -, -, hfam, -⟩ :=
    exists_reebOrbit_families_finite H hH T hnd
  have key : ∀ S : Finset ℝ, (∀ x ∈ S, 0 < x) → ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ S, γ < x := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · have := hS _ (S.min'_mem hne)
      exact ⟨S.min' hne / 2, by linarith, fun x hx => by linarith [S.min'_le x hx]⟩
  classical
  let S₁ : Finset ℝ := Finset.univ.image fun i => (Q i).T
  let S₂ : Finset ℝ := (Finset.univ.image fun p : Fin N × Fin N =>
    |(Q p.1).T - (Q p.2).T|).filter (0 < ·)
  obtain ⟨γ, hγ, h⟩ := key (S₁ ∪ S₂) (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (Q i).T_pos
    · exact (Finset.mem_filter.1 hx).2)
  refine ⟨γ, hγ, fun R hR => ?_, fun R₁ R₂ hR₁ hR₂ hne => ?_⟩
  · obtain ⟨i, hi, -⟩ := hfam R hR
    rw [← hi]
    exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · obtain ⟨i, hi, -⟩ := hfam R₁ hR₁
    obtain ⟨j, hj, -⟩ := hfam R₂ hR₂
    rw [← hi, ← hj] at hne ⊢
    exact h _ (Finset.mem_union_right _ (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩, abs_pos.2 (sub_ne_zero.2 hne)⟩))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (T : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ T → Q.IsNondegenerate) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ Q : ReebOrbit H, Q.T ≤ T → γ < Q.T) ∧
      ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ T → Q₂.T ≤ T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T| :=
  FiniteEnergyPlane.exists_pos_lt_period_gap_aux H hH T hnd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- If every periodic Reeb orbit of period at most `T` on a strictly star-shaped level is nondegenerate, then the periods
at most `T` are bounded below by some `γ > 0`, and distinct such periods differ by more than `γ`. -/
theorem exists_pos_lt_period_gap {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (T : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.T ≤ T → Q.IsNondegenerate) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ Q : ReebOrbit H, Q.T ≤ T → γ < Q.T) ∧
      ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ T → Q₂.T ≤ T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T| := by
  first
  | exact _root_.solution H hH T hnd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
