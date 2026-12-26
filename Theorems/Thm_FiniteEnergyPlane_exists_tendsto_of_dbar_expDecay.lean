import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `f, g : ℝ × ℝ → ℝ` be `C¹` on `(s₀, ∞) × ℝ` and `1`-periodic in `t` there, with
`∂ₜf, ∂ₜg → 0` uniformly in `t` as `s → +∞`. If the Cauchy–Riemann defect of `f + i g` decays
exponentially, `|∂ₛf - ∂ₜg| + |∂ₜf + ∂ₛg| ≤ C e^{-δs}` with `δ > 0`, then `f` and `g` converge
uniformly in `t`: there are constants `d, c` with `f - d → 0` and `g - c → 0` uniformly in `t`. -/
theorem exists_tendsto_of_dbar_expDecay (f g : ℝ × ℝ → ℝ) (s₀ : ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Ioi s₀ ×ˢ Set.univ))
    (hg : ContDiffOn ℝ 1 g (Set.Ioi s₀ ×ˢ Set.univ))
    (hper : ∀ s > s₀, ∀ t : ℝ, f (s, t + 1) = f (s, t) ∧ g (s, t + 1) = g (s, t))
    (ht : ∀ η > 0, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      |fderiv ℝ f (s, t) (0, 1)| ≤ η ∧ |fderiv ℝ g (s, t) (0, 1)| ≤ η)
    (δ C : ℝ) (hδ : 0 < δ)
    (hdbar : ∀ s > s₀, ∀ t : ℝ,
      |fderiv ℝ f (s, t) (1, 0) - fderiv ℝ g (s, t) (0, 1)| +
        |fderiv ℝ f (s, t) (0, 1) + fderiv ℝ g (s, t) (1, 0)| ≤ C * Real.exp (-(δ * s))) :
    ∃ d c : ℝ, TendstoZeroUnif (fun p : ℝ × ℝ => f p - d) ∧
      TendstoZeroUnif (fun p : ℝ × ℝ => g p - c) := by
  sorry

end FiniteEnergyPlane
