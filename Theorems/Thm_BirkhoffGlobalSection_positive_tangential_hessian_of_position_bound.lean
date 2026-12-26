import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- A sufficient condition for convexity of the selected component, stated in the position variables only.
`X + iY` is the position relative to the primary at `(-μ, 0)`, `r` its modulus, and `u` the inverse
distance to the other primary. The first bound excludes the circle `r = R`; the second is required inside it,
at positions allowed by the energy. -/
theorem positive_tangential_hessian_of_position_bound (μ c R : ℝ)
    (hc : μ ^ 2 + 2 * μ < 2 * c) (hR : 0 < R)
    (hbar : ∀ X Y u : ℝ, X ^ 2 + Y ^ 2 = R ^ 2 → 0 < u → u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 →
      ((1 - μ) * (1 + R ^ 3 / 2) + μ * R / 2 * (1 + R ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * R / 2) < 0)
    (hpos : ∀ r X Y u : ℝ, 0 < r → r < R → X ^ 2 + Y ^ 2 = r ^ 2 → 0 < u →
      u ^ 2 * ((1 - X) ^ 2 + Y ^ 2) = 1 →
      0 ≤ ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2) →
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ∃ t k k' M : ℝ, 0 < k ∧ 0 < k' ∧ 1 ≤ k * k' ∧ 0 ≤ M ∧
        9 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 ≤ M ^ 2 ∧
        0 < ((2 * c + μ * (1 - μ)) / 2 - 15 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
          + (1 - u ^ 3) * (14 * r ^ 2 - 10 * X) + 12 * (r ^ 2 - X) ^ 2 * u ^ 5)) * a ^ 2
          + 2 * ((-μ * (3 * (1 - u ^ 3) + 6 * (r ^ 2 - X) * u ^ 5)) * Y) * a * b
          + ((2 * c + μ * (1 - μ)) / 2 - 3 / 2 * (1 - μ) * r ^ 2 - μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u
          + (1 - u ^ 3) * (2 * r ^ 2 + 2 * X) + 12 * Y ^ 2 * u ^ 5)) * b ^ 2
          + r * (2 * t * (a * (3 / 2 * (1 - μ) * r ^ 2 + μ / 2 * (1 + r ^ 2 - 2 * X + 2 * u + 2 * (r ^ 2 - X) * (1 - u ^ 3)) - (2 * c + μ * (1 - μ)) / 2)
            + b * (μ * (1 - u ^ 3) * Y))
            - t ^ 2 * ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2))
          - M * (k * r / 2 + k' * ((1 - μ) * (1 + r ^ 3 / 2) + μ * r / 2 * (1 + r ^ 2 - 2 * X + 2 * u) - (2 * c + μ * (1 - μ)) * r / 2))) :
    HasPositiveTangentialHessianOn (leviCivitaHamiltonian μ c) (leftEnergyComponent μ c) := by sorry

end BirkhoffGlobalSection
