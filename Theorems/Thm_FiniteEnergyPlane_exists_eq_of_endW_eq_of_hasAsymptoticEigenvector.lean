import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Injectivity far out along an end with an asymptotic eigenvector. Let `P` be a prime periodic
Reeb orbit and let `u` be asymptotic to `P` at `∞` (`IsNondegenerateEnd`), with an asymptotic
eigenvalue `μ` and eigenvector `v` there in the coordinates `cylInf` (Hryniewicz, Theorem 2.11).
Then for some `S`, the map `(s, t) ↦ w(s, t) = proj (u (e^{2π(s+it)}))` on `s ≥ S` takes equal
values only at the same point `e^{2π(s+it)}`. -/
theorem exists_eq_of_endW_eq_of_hasAsymptoticEigenvector {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (u : ℂ → V n)
    (huP : IsNondegenerateEnd H u cylInf P 1) (μ : ℝ) (v : ℝ → V n)
    (hv : HasAsymptoticEigenvector H J u cylInf P 1 μ v) :
    ∃ S : ℝ, ∀ s s' t t' : ℝ, S ≤ s → S ≤ s' →
      endW H u cylInf (s, t) = endW H u cylInf (s', t') → cylInf s t = cylInf s' t' := by
  sorry

end FiniteEnergyPlane
