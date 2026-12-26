import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform local `C^m` bounds at interior points for `J̃`-holomorphic half-disks of growing radius with
bounded gradient. Let `S = H⁻¹(1)` be a strictly star-shaped level with a compatible complex structure `J`
on `ξ`, and `J̃` the associated almost complex structure on `ℝ^{2n+2} \ {0}`. Let `R k → ∞` and let `v k` be
`C^∞` and nonvanishing on the closed half-disk `{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior,
with real boundary points mapped into `S` and `|∇v k| ≤ 2` on the interior. Then every point `z₀` of the
open upper half-plane has a neighbourhood `B(z₀, δ)` on which, for each `m`, the `m`-th derivative of `v k`
within the closed upper half-plane is bounded uniformly in all sufficiently large `k`. -/
theorem exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (z₀ : ℂ) (hz₀ : 0 < z₀.im) :
    ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ δ,
      ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
