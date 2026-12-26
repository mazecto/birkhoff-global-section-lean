import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Uniform spectral gaps of the asymptotic loop operator `A = -J₀ ∂ₜ - S∞`: for every `δ > 0`
there is `c > 0` such that every interval `[a, a + δ]` contains some `λ` with
`c ∫₀¹ ‖u‖² ≤ ∫₀¹ ‖(A - λ) u‖²` for all `C¹`, `1`-periodic loops `u`. -/
theorem exists_uniform_loop_gap {n : ℕ} (Sinf : ℝ → CauchyRiemannIndex.Mat n)
    (hSinf : CauchyRiemannIndex.IsSymLoop Sinf) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∀ a : ℝ, ∃ l ∈ Set.Icc a (a + δ), ∀ u u' : ℝ → CauchyRiemannIndex.Vec n,
      (∀ t, HasDerivAt u (u' t) t) → Continuous u' → Function.Periodic u 1 →
      c * ∫ t in (0:ℝ)..1, ‖u t‖ ^ 2 ≤ ∫ t in (0:ℝ)..1,
        ‖-(Matrix.toEuclideanLin (CauchyRiemannIndex.J₀ n) (u' t)) -
          Matrix.toEuclideanLin (Sinf t) (u t) - l • u t‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
