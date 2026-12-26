import Definitions.Def_BirkhoffGlobalSection

open Set

namespace BirkhoffGlobalSection

/-- The planar restricted three-body equation near the primary of mass `1 - μ`, written in the angle `θ` with a scaled distance `x` and a scaled
velocity `ν` relative to the circular motion, at energies less than `1/50` from the critical one. There are `η > 0` and `A` such that the arcs that
start at `θ = -π/2` with `ν = (A + σ η) i`, `|σ| ≤ 1`, satisfy `|ν| ≤ 1/25` up to `θ = 0`, and for `σ = ± 1` the sign of `Re ν(0)` is that of `σ`. -/
theorem scaled_quarter_arc_sign {μ a d : ℝ} (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a) (hμ0 : 0 ≤ μ)
    (hμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50) :
    ∃ eta X A : ℝ, 0 < eta ∧ 0 < X ∧ X ≤ 1 / 5 ∧ a * X ≤ 1 / 2 ∧
      (1 - μ) / a ^ 3 < X * (1 - 1 / 25 + ((1 / 25) ^ 2 / 2 - μ * (X ^ 2 / (1 - a * X))) / (1 + X)) ∧ |A| + eta ≤ 1 / 25 ∧
      ∀ θe : ℝ, -(Real.pi / 2) ≤ θe → θe ≤ 0 →
      ∀ (ν : ℝ → ℂ) (x : ℝ → ℝ) (q : ℝ → ℂ) (T : ℝ → ℝ) (H : ℝ → ℂ),
        (∀ θ, q θ = ((a * x θ : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) →
        (∀ θ, T θ = ‖1 - q θ‖⁻¹ - 1 - (q θ).re) →
        (∀ θ, H θ = starRingEnd ℂ (q θ) * (((‖1 - q θ‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ (q θ))⁻¹ - 1) + ((T θ / (1 + x θ) : ℝ) : ℂ)) →
        ContinuousOn ν (Icc (-(Real.pi / 2)) θe) → ContinuousOn x (Icc (-(Real.pi / 2)) θe) →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe, 0 < x θ) → x (-(Real.pi / 2)) < X →
        (∀ θ ∈ Icc (-(Real.pi / 2)) θe,
          x θ * (1 + (ν θ).im + (‖ν θ‖ ^ 2 / 2 - μ * (T θ / a ^ 2)) / (1 + x θ)) = (1 - μ) / a ^ 3) →
        (∀ θ ∈ Ico (-(Real.pi / 2)) θe, HasDerivWithinAt ν
          ((-2 * Complex.I * ν θ - ν θ ^ 2 + ((x θ * ‖ν θ‖ ^ 2 / (1 + x θ) : ℝ) : ℂ) + 2 * μ * (H θ / (a : ℂ) ^ 2)) /
            ((1 + x θ + (ν θ).im : ℝ) : ℂ)) (Ici θ) θ) →
        ∀ σ : ℝ, |σ| ≤ 1 → ν (-(Real.pi / 2)) = ((A + σ * eta : ℝ) : ℂ) * Complex.I →
          (∀ θ ∈ Icc (-(Real.pi / 2)) θe, ‖ν θ‖ ≤ 1 / 25) ∧ (θe = 0 → (σ = 1 ∨ σ = -1) → 0 < σ * (ν 0).re) := by sorry

end BirkhoffGlobalSection
