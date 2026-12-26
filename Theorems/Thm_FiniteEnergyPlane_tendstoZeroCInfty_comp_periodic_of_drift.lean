import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `Φ(φ, v)` be smooth on `ℝ × B(0, r)`, `T`-periodic in `φ`, with `Φ(φ, 0) = 0`. Let `θ` be
smooth on a half-plane `(s₂, ∞) × ℝ` with every derivative of order `≥ 1` bounded there for large
`s` (`θ` itself need not be bounded). If `v(s, t) → 0` in `C^∞` on the end, then so does
`Φ(a t + θ(s, t), v(s, t))`, for any `a ∈ ℝ`. -/
theorem tendstoZeroCInfty_comp_periodic_of_drift {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : ℝ × E → F) (T r a : ℝ) (hT : 0 < T) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ ball (0 : E) r))
    (hper : ∀ (φ : ℝ) (v : E), ‖v‖ < r → Φ (φ + T, v) = Φ (φ, v))
    (h0 : ∀ φ : ℝ, Φ (φ, 0) = 0) (θ : ℝ × ℝ → ℝ)
    (hθs : ∃ s₂ : ℝ, ContDiffOn ℝ ∞ θ (Set.Ioi s₂ ×ˢ Set.univ))
    (hθ : ∀ m : ℕ, 1 ≤ m → ∃ B s₂ : ℝ, ∀ s ≥ s₂, ∀ t : ℝ, ‖iteratedFDeriv ℝ m θ (s, t)‖ ≤ B)
    (v : ℝ × ℝ → E) (hv : TendstoZeroCInfty v) :
    TendstoZeroCInfty (fun p : ℝ × ℝ => Φ (a * p.2 + θ p, v p)) := by
  sorry

end FiniteEnergyPlane
