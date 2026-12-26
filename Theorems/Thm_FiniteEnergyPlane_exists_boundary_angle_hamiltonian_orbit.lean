import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The boundary circle of a spanning disk of a prime Reeb orbit, parametrized by a Hamiltonian orbit through a
smooth angle with positive derivative. -/
theorem exists_boundary_angle_hamiltonian_orbit (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsPrime) (e : ℂ → V 1) (ρ : ℝ) (hsd : IsSpanningDisk H (Set.range P.x) e ρ) :
    ∃ (R : HryniewiczCriterion.PeriodicOrbit (fun x => H (ofR4 x))) (φ : ℝ → ℝ),
      Set.range P.x = Set.range (fun τ => ofR4 (R.x τ)) ∧
      P.T = ∫ τ in (0 : ℝ)..R.T, liouville (ofR4 (R.x τ)) (deriv (fun s => ofR4 (R.x s)) τ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ (∀ s, φ (s + 1) = φ s + 2 * π) ∧
      ∀ s, e (Complex.exp ((φ s : ℂ) * Complex.I)) = ofR4 (R.x (R.T * s)) := by
  sorry

end FiniteEnergyPlane
