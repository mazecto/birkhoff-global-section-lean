import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `u` converge exponentially fast in `C^∞` to the trivial cylinder over `P` at `∞`, and let
`x` satisfy `c₀ |τ - τ'| ≤ ‖x τ - x τ'‖` for `|τ - τ'| ≤ T / 2`. Then outside some ball the
symplectization coordinates of `u` satisfy a lower Lipschitz bound in the scale `1 + ‖z‖ + ‖z'‖`. -/
theorem exists_mul_norm_sub_le_of_hasExpAsymptoticsEnd {n : ℕ} (H : V n → ℝ) (u : ℂ → V n)
    (P : ReebOrbit H) (b : ℝ) (hb : 0 < b) (hexp : HasExpAsymptoticsEnd H u cylInf P 1 b)
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hsep : ∀ τ τ' : ℝ, |τ - τ'| ≤ P.T / 2 → c₀ * |τ - τ'| ≤ ‖P.x τ - P.x τ'‖) :
    ∃ c > 0, ∃ R > 0, ∀ z z' : ℂ, R ≤ ‖z‖ → R ≤ ‖z'‖ →
      c * ‖z - z'‖ ≤ (1 + ‖z‖ + ‖z'‖) *
        (|aCoord H (u z) - aCoord H (u z')| + ‖proj H (u z) - proj H (u z')‖) := by
  sorry

end FiniteEnergyPlane
