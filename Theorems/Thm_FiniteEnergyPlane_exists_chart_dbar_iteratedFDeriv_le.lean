import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Uniform derivative bounds for `∂̄_{J̃}` in a chart. Let `S = H⁻¹(1)` be strictly star-shaped, `J₀` a
compatible complex structure on `ξ`, and `Φ : ℂ × V 1 → V 1` smooth on `D̄ × B(0, r)` with `Φ (z, 0) ≠ 0`
for `z ∈ D̄`. For a complex structure `J` write
`f_J (z, (v, P)) = DΦ(z, v)(1, P 1) + J̃(Φ(z, v)) DΦ(z, v)(i, P i)` on `ℂ × (V 1 × (ℂ →L[ℝ] V 1))`.
There are `0 < ρ ≤ r` and `M` such that `Φ (z, v) ≠ 0` for `z ∈ D̄`, `‖v‖ < ρ`, and for every `ε ≤ 1`
and every compatible `J` that is `ε`-close to `J₀` in `C³`, on `Ω = D × B(0, ρ)` the map `f_J` is `C³`
with all derivatives of order `≤ 3` bounded by `M`, and the derivatives of `f_J - f_{J₀}` of order `≤ 2`
are bounded by `M ε`. -/
theorem exists_chart_dbar_iteratedFDeriv_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (r : ℝ) (hr : 0 < r)
    (Φ : ℂ × V 1 → V 1) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0)
    (f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1)
    (hf : ∀ J x, f J x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      Jtilde H J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I))) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ < ρ → Φ (z, v) ≠ 0) ∧
      ∀ ε : ℝ, ε ≤ 1 → ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
        IsXiClose H 3 ε J J₀ →
        ContDiffOn ℝ 3 (f J) (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ) ∧
        ∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ,
          (∀ m ≤ 3, ‖iteratedFDeriv ℝ m (f J) x‖ ≤ M) ∧
          ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y => f J y - f J₀ y) x‖ ≤ M * ε := by
  sorry

end FiniteEnergyPlane
