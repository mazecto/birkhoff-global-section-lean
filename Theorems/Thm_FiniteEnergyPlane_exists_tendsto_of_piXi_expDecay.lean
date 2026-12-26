import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `(a, w)` be a smooth map from a half-cylinder `s > s₀` to `ℝ × S`, `S` a strictly star-shaped
level, with `∂ₛa = λ(∂ₜw)`, `∂ₜa = -λ(∂ₛw)` and `a` `1`-periodic in `t`. Suppose that all derivatives of
order `≥ 1` of `a - Ts` tend to `0` uniformly, that `Dw` is bounded, and that for large `s` the slices
`w(s, ·)` are uniformly close to phase shifts `x(T · + c)` of a periodic Reeb orbit `P = (x, T)`, where
`c` may depend on `s`. If `π ∂ₛw` decays exponentially, then `a - Ts` converges to a constant, and
`w(s, ·)` converges exponentially to one phase shift of `P`. -/
theorem exists_tendsto_of_piXi_expDecay {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (a : ℝ × ℝ → ℝ) (w : ℝ × ℝ → V n) (s₀ : ℝ)
    (ha : ContDiffOn ℝ ∞ a (Set.Ioi s₀ ×ˢ Set.univ)) (hw : ContDiffOn ℝ ∞ w (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s t : ℝ, a (s, t + 1) = a (s, t)) (hS : ∀ s > s₀, ∀ t : ℝ, w (s, t) ∈ energySurface H)
    (hcr : ∀ s > s₀, ∀ t : ℝ,
      fderiv ℝ a (s, t) (1, 0) = liouville (w (s, t)) (fderiv ℝ w (s, t) (0, 1)) ∧
      fderiv ℝ a (s, t) (0, 1) = -liouville (w (s, t)) (fderiv ℝ w (s, t) (1, 0)))
    (ha1 : ∀ m : ℕ, 1 ≤ m → ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => a p - P.T * p.1) (s, t)‖ ≤ ε)
    (hclose : ∀ ε > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∃ c : ℝ, ∀ t : ℝ, ‖w (s, t) - P.x (P.T * t + c)‖ ≤ ε)
    (B : ℝ) (hB : ∀ s > s₀, ∀ t : ℝ, ‖fderiv ℝ w (s, t)‖ ≤ B) (δ C : ℝ) (hδ : 0 < δ)
    (hdec : ∀ s > s₀, ∀ t : ℝ,
      ‖piXi H (w (s, t)) (fderiv ℝ w (s, t) (1, 0))‖ ≤ C * Real.exp (-(δ * s))) :
    ∃ d c b : ℝ, 0 < b ∧ TendstoZeroUnif (fun p : ℝ × ℝ => a p - P.T * p.1 - d) ∧
      TendstoZeroUnif (fun p : ℝ × ℝ => Real.exp (b * p.1) • (w p - P.x (P.T * p.2 + c))) := by
  sorry

end FiniteEnergyPlane
