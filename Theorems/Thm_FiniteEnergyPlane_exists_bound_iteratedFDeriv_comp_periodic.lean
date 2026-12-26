import Theorems.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_periodic

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `Φ(φ, v)` be smooth on `ℝ × B(0, r)` and `T`-periodic in `φ`. For each order `m` and bound
`B` there is `M` such that, for every `b ∈ ℝ`, every open `Ω ⊆ ℝ²`, every `p ∈ Ω` and every map `V`
smooth on `Ω` with `‖V‖ ≤ r / 2` on `Ω` and derivatives of order `≤ m` at `p` bounded by `B`, the
`m`-th derivative of `q ↦ Φ(a q₂ + b, V q)` at `p` is bounded by `M`. -/
theorem exists_bound_iteratedFDeriv_comp_periodic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : ℝ × E → F) (T r a : ℝ) (hT : 0 < T) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ ball (0 : E) r))
    (hper : ∀ (φ : ℝ) (v : E), ‖v‖ < r → Φ (φ + T, v) = Φ (φ, v)) (m : ℕ) (B : ℝ) :
    ∃ M : ℝ, ∀ (b : ℝ) (V : ℝ × ℝ → E) (Ω : Set (ℝ × ℝ)) (p : ℝ × ℝ), IsOpen Ω → p ∈ Ω →
      ContDiffOn ℝ ∞ V Ω → (∀ q ∈ Ω, ‖V q‖ ≤ r / 2) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i V p‖ ≤ B) →
      ‖iteratedFDeriv ℝ m (fun q : ℝ × ℝ => Φ (a * q.2 + b, V q)) p‖ ≤ M := by
  sorry

end FiniteEnergyPlane
