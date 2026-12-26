import Mathlib

namespace BirkhoffGlobalSection

/-- Bounds for the mass ratio `μ` and the scale `a` of the energy in terms of the distance `d` of the inner equilibrium, for subcritical energies
less than `1/50` from the critical one, on seven ranges of `d` that cover `[1/2, 1]`. -/
theorem critical_strip_parameter_bounds {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    (1 / 2 ≤ d → d ≤ 127 / 250 → μ ≤ 1 / 2 ∧ a ≤ 37 / 20 ∧ 327 / 4000 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 21 / 250 * a ^ 3) ∧
    (127 / 250 ≤ d → d ≤ 131 / 250 → μ ≤ 481 / 1000 ∧ a ≤ 943 / 500 ∧ 329 / 4000 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 17 / 200 * a ^ 3) ∧
    (131 / 250 ≤ d → d ≤ 277 / 500 → μ ≤ 221 / 500 ∧ a ≤ 973 / 500 ∧ 333 / 4000 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 349 / 4000 * a ^ 3) ∧
    (277 / 500 ≤ d → d ≤ 153 / 250 → μ ≤ 93 / 250 ∧ a ≤ 1013 / 500 ∧ 171 / 2000 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 369 / 4000 * a ^ 3) ∧
    (153 / 250 ≤ d → d ≤ 351 / 500 → μ ≤ 31 / 125 ∧ a ≤ 1037 / 500 ∧ 181 / 2000 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 407 / 4000 * a ^ 3) ∧
    (351 / 500 ≤ d → d ≤ 447 / 500 → μ ≤ 27 / 250 ∧ a ≤ 519 / 250 ∧ 1 / 10 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 97 / 800 * a ^ 3) ∧
    (447 / 500 ≤ d → d ≤ 1 → μ ≤ 1 / 200 ∧ a ≤ 203 / 100 ∧ 477 / 4000 * a ^ 3 ≤ 1 - μ ∧ 1 - μ ≤ 1 / 8 * a ^ 3) := by sorry

end BirkhoffGlobalSection
