import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Translates of the members of a family through an embedded plane have different images. Let `u`
be an embedded plane avoiding `0` and asymptotic to `P` at `∞`, and let `g : ℂ × (-r, r) → V 1` be
`C¹` with `g(·, 0) = u`, avoiding `0`, with `g(·, t)` tending to `u` in the sense of `IsCylCloseTo`
as `t → 0`, and such that `Dg(0, 0)(Δ, δt) + λ • g(0, 0) = 0` forces `Δ = 0`, `δt = 0`, `λ = 0`.
Then for some `r' ∈ (0, r]` the images of `e^{2c} • g(·, t)`, `(c, t) ∈ (-r', r')²`, are pairwise
different: equal images force equal parameters. -/
theorem range_shiftA_eq_imp_of_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (u : ℂ → V 1) (hu0 : ∀ z, u z ≠ 0)
    (huP : IsNondegenerateEnd H u cylInf P 1) (hue : IsEmbeddedPlane u)
    (r : ℝ) (hr : 0 < r) (g : ℂ × ℝ → V 1) (hg : ContDiffOn ℝ 1 g (Set.univ ×ˢ Set.Ioo (-r) r))
    (hg0 : ∀ z, g (z, 0) = u z) (hne : ∀ t ∈ Set.Ioo (-r) r, ∀ z, g (z, t) ≠ 0)
    (hclose : ∀ ε > 0, ∃ r' ∈ Set.Ioc 0 r, ∀ t ∈ Set.Ioo (-r') r',
      IsCylCloseTo H ε (fun z => g (z, t)) u)
    (htr : ∀ (Δ : ℂ) (δt lam : ℝ), fderiv ℝ g (0, 0) (Δ, δt) + lam • g (0, 0) = 0 →
      Δ = 0 ∧ δt = 0 ∧ lam = 0) :
    ∃ r' ∈ Set.Ioc 0 r, ∀ c ∈ Set.Ioo (-r') r', ∀ t ∈ Set.Ioo (-r') r',
      ∀ c' ∈ Set.Ioo (-r') r', ∀ t' ∈ Set.Ioo (-r') r',
        Set.range (shiftA c (fun z => g (z, t))) = Set.range (shiftA c' (fun z => g (z, t'))) →
          c = c' ∧ t = t' := by
  sorry

end FiniteEnergyPlane
