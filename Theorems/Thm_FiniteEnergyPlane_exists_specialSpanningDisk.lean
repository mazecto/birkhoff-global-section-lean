import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FiniteEnergyPlane_charField_eq_zero_of_periodic
import Theorems.Thm_FiniteEnergyPlane_leavesRadiateFrom_of_hasNicelyEllipticPoint
import Theorems.Thm_FiniteEnergyPlane_exists_spanningDisk_transverse_near_boundary
import Theorems.Thm_FiniteEnergyPlane_exists_spanningDisk_no_periodicOrbit

section




namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- the special disk from the milestones -/
private theorem ssd_special (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C) :
    ∃ (e' : ℂ → V 1) (z₁ : ℂ), IsSpecialSpanningDisk H P e' z₁ ∧ diskArea e' < ENNReal.ofReal C := by
  obtain ⟨η, hη, hηC⟩ : ∃ η : ℝ, 0 < η ∧ diskArea e + ENNReal.ofReal η < ENNReal.ofReal C := by
    have hfin : diskArea e ≠ ⊤ := (hC.trans_le le_top).ne
    have h1 : (diskArea e).toReal < C := by
      have := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hC
      exact this
    refine ⟨(C - (diskArea e).toReal) / 2, by linarith, ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x = (diskArea e).toReal := ⟨_, rfl⟩
    have hx' : diskArea e = ENNReal.ofReal x := by rw [hx, ENNReal.ofReal_toReal hfin]
    rw [← hx] at h1 ⊢
    have h0 : 0 ≤ x := hx ▸ ENNReal.toReal_nonneg
    rw [hx', ← ENNReal.ofReal_add h0 (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨e₁, ρ₁, z₁, h1, h2, h3, h4⟩ := exists_spanningDisk_transverse_near_boundary H hH P hP
    (hnd P) hcz e ρ he z₀ hz₀ η hη
  obtain ⟨e₂, ρ₂, z₂, g1, g2, g3, g4, g5⟩ := exists_spanningDisk_no_periodicOrbit H hH P C
    hnd e₁ ρ₁ h1 z₁ h2 (h3.trans hηC) h4
  refine ⟨e₂, z₂, ⟨⟨ρ₂, g1.1, g2⟩, g1.2.1, g1.2.2, ?_, g4, g5⟩, g3⟩
  refine leavesRadiateFrom_of_hasNicelyEllipticPoint e₂ g1.1.1 ρ₂ g1.1.2.1 z₂ g2 g1.2.2 ?_
  intro σ T hσ hr
  exact hσ.2.1 (charField_eq_zero_of_periodic H hH e₂ ρ₂ g1.1 σ T hσ.1 hσ.2.2.1 hσ.2.2.2
    (hr.trans (ball_subset_ball g1.1.2.1.le)))


end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C) :
    ∃ (e' : ℂ → V 1) (z₁ : ℂ), IsSpecialSpanningDisk H P e' z₁ ∧ diskArea e' < ENNReal.ofReal C :=
  ssd_special H hH P hP C hnd hcz e ρ he z₀ hz₀ hC

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Lemma 3.3, at a fixed contact form. Let `P` be a prime periodic Reeb orbit with a
spanning disk of area less than `C` whose characteristic field has exactly one zero, positive and nicely elliptic. If every
periodic Reeb orbit is nondegenerate and `P` has Conley–Zehnder index at least `3`, then `P` has a special spanning disk of area less than `C`. -/
theorem exists_specialSpanningDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (C : ℝ)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) (hcz : P.IsCZAtLeast 3)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsSpanningDisk H (Set.range P.x) e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (hC : diskArea e < ENNReal.ofReal C) :
    ∃ (e' : ℂ → V 1) (z₁ : ℂ), IsSpecialSpanningDisk H P e' z₁ ∧ diskArea e' < ENNReal.ofReal C := by
  first
  | exact _root_.solution H hH P hP C hnd hcz e ρ he z₀ hz₀ hC
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
