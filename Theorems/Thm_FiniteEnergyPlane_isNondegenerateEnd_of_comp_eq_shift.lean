import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Nondegeneracy of an end does not depend on a shift of the cylinder coordinate: if
`w'(e(s, t)) = w(e'(s + ℓ, t))` for all `s, t`, and `w'` is nondegenerately asymptotic to `P` with sign
`ε` along `e`, then `w` is nondegenerately asymptotic to `P` with sign `ε` along `e'`. -/
theorem isNondegenerateEnd_of_comp_eq_shift {n : ℕ} (H : V n → ℝ) (w w' : ℂ → V n)
    (e e' : ℝ → ℝ → ℂ) (ℓ : ℝ) (he : ∀ s t, w' (e s t) = w (e' (s + ℓ) t)) (P : ReebOrbit H) (ε : ℝ)
    (h : IsNondegenerateEnd H w' e P ε) : IsNondegenerateEnd H w e' P ε := by
  sorry

end FiniteEnergyPlane
