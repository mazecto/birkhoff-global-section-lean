import Definitions.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Real fibres over the unit circle cover a uniform neighbourhood of the zero section. Let `e : ℂ → E` be smooth, injective and
immersive on the disk `B_ρ`, let `Φ : ℂ × ℂ → E` be smooth with injective derivative at the points `(ccwLoop 1 t, b)`, `b` real with
`|b| < c`, and let `g : ℝ × ℝ → ℂ` be continuous with `g (t, b) ∈ B_ρ` and `Φ (ccwLoop 1 t, b) = e (g (t, b))` for `|b| < c`. For every
`s > 0` there is `κ > 0` such that every point at distance less than `κ` from some `g (t, 0)` equals `g (t', b)` for some real
`t', b` with `|t' - t| < s`, `|b| < s`, `|b| < c`. -/
theorem exists_real_fibre_preimage_of_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : ℂ → E) (ρ : ℝ) (he : ContDiff ℝ ∞ e)
    (hinj : InjOn e (ball 0 ρ)) (himm : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z))
    (c : ℝ) (hc : 0 < c) (Φ : ℂ × ℂ → E)
    (hΦ : ∀ t b : ℝ, |b| < c → ContDiffAt ℝ ∞ Φ (ccwLoop 1 t, (b : ℂ)) ∧
      Function.Injective (fderiv ℝ Φ (ccwLoop 1 t, (b : ℂ))))
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hgΦ : ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball (0 : ℂ) ρ ∧
      Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (s : ℝ) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, ∀ y : ℂ, dist y (g (t, 0)) < κ →
      ∃ t' b : ℝ, |t' - t| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y := by
  sorry

end FiniteEnergyPlane
