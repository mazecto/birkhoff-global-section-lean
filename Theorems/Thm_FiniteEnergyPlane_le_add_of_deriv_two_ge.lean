import Mathlib

namespace FiniteEnergyPlane

open Set

/-- On `[s - 1, s + 1]`, let `H' = H₁`, `H₁' = H₂ ≥ -B` with `B ≥ 0`, and let `D' = D₁` with
`D₁ ≥ H - B'` and `|D| ≤ L`. Then `H(s) ≤ L + B / 2 + B'`. -/
theorem le_add_of_deriv_two_ge (H H1 H2 D Dd : ℝ → ℝ) (s B B' L : ℝ) (hB : 0 ≤ B)
    (hH : ∀ x ∈ Icc (s - 1) (s + 1), HasDerivAt H (H1 x) x)
    (hH1 : ∀ x ∈ Icc (s - 1) (s + 1), HasDerivAt H1 (H2 x) x)
    (hH2 : ∀ x ∈ Icc (s - 1) (s + 1), -B ≤ H2 x)
    (hDd : ∀ x ∈ Icc (s - 1) (s + 1), HasDerivAt D (Dd x) x)
    (hDH : ∀ x ∈ Icc (s - 1) (s + 1), H x - B' ≤ Dd x)
    (hL : ∀ x ∈ Icc (s - 1) (s + 1), |D x| ≤ L) :
    H s ≤ L + B / 2 + B' := by
  sorry

end FiniteEnergyPlane
