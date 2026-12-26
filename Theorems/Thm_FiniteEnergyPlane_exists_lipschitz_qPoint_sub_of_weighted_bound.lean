import Definitions.Def_FiniteEnergyPlane_QMember

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Change of the weighted Cauchy–Riemann expression `qPoint` under a change of the structure `J`. If `J' - J` satisfies, with a
constant `η`, a weighted pointwise bound and a weighted local Lipschitz bound on `ℂ × ball 0 ρ` (the factor in front of the
tangential slot decays like `(1 + ‖z‖) ^ (lam / 2π) + ‖w‖` with `lam < δ`), then `x ↦ qPoint J' x - qPoint J x` is, on a fixed
ball of unknowns, a map to `L⁴ × L⁴` whose value at `0` and whose Lipschitz constant are at most `K * η`. The radius `ε` and
the constant `K` depend only on `ρ` and the weights. -/
theorem exists_lipschitz_qPoint_sub_of_weighted_bound (ρ lam δ δT : ℝ) (hρ : 0 < ρ) (hlam : lam < δ) (hδ : δ < 0)
    (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ) (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∃ K > 0, ∀ (J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      ContinuousOn J (univ ×ˢ ball (0 : ℂ) ρ) → ContinuousOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      ∀ η : ℝ, 0 ≤ η →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ N : QDom → LpCyl 1 4 × LpCyl 1 4, ‖N 0‖ ≤ K * η ∧
        (∀ x ∈ ball (0 : QDom) ε, ∀ y ∈ ball (0 : QDom) ε, ‖N x - N y‖ ≤ K * η * ‖x - y‖) ∧
        ∀ x ∈ ball (0 : QDom) ε,
          (((N x).1 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).1) ∧
          (((N x).2 : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure]
            fun q => cToVec (qPoint J' χT χN β x q - qPoint J χT χN β x q).2) := by
  sorry

end FiniteEnergyPlane
