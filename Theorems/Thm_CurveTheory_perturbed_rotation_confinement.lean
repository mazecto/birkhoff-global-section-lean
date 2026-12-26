import Mathlib

open Set Real

namespace CurveTheory

/-- A solution of `y' = -i n y + E` on `[0, S]`, `S ≤ L`, where `E` is, up to a nonpositive real part `-Q` with `Q ≤ q`, bounded by
`P₀ + P₁ |Im (y + A)|` as long as `|y + A| ≤ δ`. Under integral bounds on `P₀`, `P₁` the solution keeps `|y + A| ≤ δ`, and if it starts at `± i η`
and `S = L`, then the sign of `Re y(L)` is the sign of the start. -/
theorem perturbed_rotation_confinement {L S n δ q b η I J σ : ℝ} (hL : 0 < L) (hS0 : 0 ≤ S) (hSL : S ≤ L) (hn : 0 < n)
    (h1 : π / 2 ≤ n * L) (h2 : n * L ≤ π) {P0 P1 : ℝ → ℝ} (c0 : Continuous P0) (c1 : Continuous P1) (p0 : ∀ s, 0 ≤ P0 s) (p1 : ∀ s, 0 ≤ P1 s)
    {y A E : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 S)) (hAc : Continuous A)
    (hd : ∀ s ∈ Ico 0 S, HasDerivWithinAt y (-Complex.I * n * y s + E s) (Ici s) s)
    (hA : ∀ s, ‖A s‖ ≤ b) (hq : 0 ≤ q) (hη : 0 < η) (hδ : 0 < δ) (hσ : |σ| ≤ 1)
    (hE : ∀ s ∈ Ico 0 S, (∀ t ∈ Icc 0 s, ‖y t + A t‖ ≤ δ) →
      ∃ Q : ℝ, 0 ≤ Q ∧ Q ≤ q ∧ ‖E s + Q‖ ≤ P0 s + P1 s * |(y s + A s).im|)
    (h0 : y 0 = σ * η * Complex.I) (hsum : b + I + η ≤ δ)
    (hI : ∫ s in (0:ℝ)..L, (q + P0 s + P1 s * δ) < I)
    (hJ : ∫ s in (0:ℝ)..L, (P0 s + P1 s * (b + I + η * |cos (n * s)|)) ≤ J)
    (hs : J + q / n < η * sin (n * L)) :
    (∀ s ∈ Icc 0 S, ‖y s + A s‖ ≤ δ) ∧ (S = L → (σ = 1 ∨ σ = -1) → 0 < σ * (y L).re) := by sorry

end CurveTheory
