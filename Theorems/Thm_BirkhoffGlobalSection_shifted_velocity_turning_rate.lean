import Definitions.Def_BirkhoffGlobalSection

namespace BirkhoffGlobalSection

/-- Let `ν` and `p` be two scaled relative velocities at the same angle `θ` and the same energy, with scaled distances `x` and `y`, `|p| ≤ 1/25`,
and let `ν = n + χ p` with a weight `χ` that decreases from `1` to `0` for `|n|` between `1/10` and `2/5` with slope at most `11/3`. If `R` is the
velocity of `n` that corresponds to the equations of motion of `ν` and `p`, then for `0 < |n| ≤ 2/5` the vector `n z` turns clockwise at a rate
at least `1/10`. -/
theorem shifted_velocity_turning_rate {μ a d : ℝ} (hμ0 : 0 ≤ μ) (hd : 1 / 2 ≤ d) (hd1 : d < 1) (ha : 0 < a)
    (hdμ : μ * ((1 - d) ^ 2 + d ^ 3 * (2 - d)) = (1 - d) ^ 2 * (1 - d ^ 3))
    (h1 : (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) < a ^ 2 / 2 - (1 - μ) / a)
    (h2 : a ^ 2 / 2 - (1 - μ) / a < (1 - μ) / d + d ^ 2 / 2 + μ * d ^ 2 / (1 - d) + 1 / 50)
    {x y θ χ k t T₁ T₂ : ℝ} {ν p n R q₁ q₂ H₁ H₂ : ℂ} (hx : 0 < x) (hxd : a * x < d) (hy : 0 < y) (hyd : a * y < d)
    (hq₁ : q₁ = ((a * x : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hq₂ : q₂ = ((a * y : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I))
    (hT₁ : T₁ = ‖1 - q₁‖⁻¹ - 1 - q₁.re) (hT₂ : T₂ = ‖1 - q₂‖⁻¹ - 1 - q₂.re)
    (hH₁ : H₁ = starRingEnd ℂ q₁ * (((‖1 - q₁‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₁)⁻¹ - 1) + ((T₁ / (1 + x) : ℝ) : ℂ))
    (hH₂ : H₂ = starRingEnd ℂ q₂ * (((‖1 - q₂‖⁻¹ : ℝ) : ℂ) * (1 - starRingEnd ℂ q₂)⁻¹ - 1) + ((T₂ / (1 + y) : ℝ) : ℂ))
    (e1 : x * (1 + ν.im + (‖ν‖ ^ 2 / 2 - μ * (T₁ / a ^ 2)) / (1 + x)) = (1 - μ) / a ^ 3)
    (e2 : y * (1 + p.im + (‖p‖ ^ 2 / 2 - μ * (T₂ / a ^ 2)) / (1 + y)) = (1 - μ) / a ^ 3)
    (hp : ‖p‖ ≤ 1 / 25) (hn : ‖n‖ = t) (ht0 : 0 < t) (ht : t ≤ 2 / 5) (hν : ν = n + χ * p) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hnear : t ≤ 1 / 10 → χ = 1 ∧ k = 0) (hup : χ ≤ 11 / 3 * (2 / 5 - t)) (hlo : 1 / 10 ≤ t → 1 - 11 / 3 * (t - 1 / 10) ≤ χ)
    (hk : |k| ≤ 11 / 3)
    (hR : R + ((k * ((starRingEnd ℂ n * R).re / t) : ℝ) : ℂ) * p
      = -2 * Complex.I * ν - ν ^ 2 + (((x * ‖ν‖ ^ 2 / (1 + x) : ℝ) : ℂ) + 2 * μ * (H₁ / (a : ℂ) ^ 2))
        - χ * ((1 + x + ν.im : ℝ) : ℂ) * ((-2 * Complex.I * p - p ^ 2 + ((y * ‖p‖ ^ 2 / (1 + y) : ℝ) : ℂ) + 2 * μ * (H₂ / (a : ℂ) ^ 2)) /
          ((1 + y + p.im : ℝ) : ℂ))) :
    (starRingEnd ℂ n * R).im + t ^ 2 * (1 + x + ν.im) ≤ -(1 / 10 * t ^ 2) := by sorry

end BirkhoffGlobalSection
