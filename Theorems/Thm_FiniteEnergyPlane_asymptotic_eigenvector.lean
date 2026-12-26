import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz, Theorem 2.11 and Lemma 2.12: let `u` be a finite-energy `J̃`-holomorphic curve on
`D \ {0}` whose puncture `0` is nondegenerate in the sense of Definition 2.9, asymptotic to a
periodic Reeb orbit `P` (not assumed nondegenerate) with sign `ε`. Then `u` converges to the
trivial cylinder over `P` exponentially fast in `C^∞`. If moreover `π du` does not vanish
identically near `0`, then `u` has an asymptotic eigenvalue `μ` with `εμ < 0` and an asymptotic
eigenvector `v` of `A_P` at the puncture. -/
theorem asymptotic_eigenvector {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n)
    (hu : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) u) (P : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u cylEnd P ε) :
    (∃ b > 0, HasExpAsymptoticsEnd H u cylEnd P ε b) ∧
      ((∀ r > 0, ∃ z ∈ ball (0 : ℂ) r \ {0}, dlambdaDensity H u z ≠ 0) →
        ∃ (μ : ℝ) (v : ℝ → V n), HasAsymptoticEigenvector H J u cylEnd P ε μ v) := by
  sorry

end FiniteEnergyPlane
