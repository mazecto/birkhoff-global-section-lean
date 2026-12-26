import Definitions.Def_FiniteEnergyPlane_QMember

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Pseudoholomorphic planes near `z ↦ (z, 0)` for structures near a standard tube structure. Let `J` be a standard tube
structure whose asymptotic loop has a winding window at `δ < 0`, and `lam < δ`. For every `ε > 0` there is `η > 0` such that every
smooth almost complex structure `J'` on `ℂ × ball 0 ρ` whose difference to `J` satisfies the weighted pointwise and local Lipschitz
bounds with constant `η` admits a smooth `J'`-holomorphic plane `G : ℂ → ℂ × ball 0 ρ` with
`‖(G z).1 - z‖ ≤ ε (1 + ‖z‖) ^ (1 - κ)` and `‖(G z).2‖ ≤ ε (1 + ‖z‖) ^ (δ / 2π)`; the exponent `κ > 0` does not depend on `ε`. -/
theorem exists_jbar_plane_of_weighted_close (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b J Jinf Sinf)
    (lam δ : ℝ) (hlam : lam < δ) (hδ : δ < 0) (hδe : ∀ e, ¬ IsLoopEigen Sinf δ e)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε > 0, ∃ η > 0, ∀ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      JHolomorphic.IsAlmostComplexOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G ∧ JHolomorphic.IsJHolomorphicOn J' univ G ∧
        (∀ z, (G z).2 ∈ ball (0 : ℂ) ρ) ∧
        (∀ z, ‖(G z).1 - z‖ ≤ ε * (1 + ‖z‖) ^ (1 - κ)) ∧
        ∀ z, ‖(G z).2‖ ≤ ε * (1 + ‖z‖) ^ (δ / (2 * π)) := by
  sorry

end FiniteEnergyPlane
