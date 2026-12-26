import Definitions.Def_FiniteEnergyPlane_CylClose

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- A one-parameter family of embedded fast planes through an embedded fast plane, uniformly close
to it. Let `u` be an embedded fast finite-energy plane asymptotic to `P` at `∞`, where the
Conley–Zehnder index of `P` is at least `3`. Then for every `l ≥ 1` and `ε > 0` there are `r > 0`
and a `C^l` map `g : ℂ × (-r, r) → V 1` with `g(·, 0) = u` such that every `g(·, t)` is an embedded
fast finite-energy plane asymptotic to `P` at `∞` and `ε`-close to `u` in the sense of
`IsCylCloseTo`; the images of the translates `e^{2c} • g(·, t)`, `(c, t) ∈ (-r, r)²`, are pairwise
different; and `D g(z, t)(Δ, δt) + λ • g(z, t) = 0` forces `Δ = 0`, `δt = 0` and `λ = 0`. -/
theorem exists_fastPlane_close_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (u : ℂ → V 1)
    (hu : IsFastPlane H J u) (huP : IsNondegenerateEnd H u cylInf P 1)
    (hue : IsEmbeddedPlane u) (l : ℕ) (hl : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∃ g : ℂ × ℝ → V 1, ContDiffOn ℝ l g (Set.univ ×ˢ Set.Ioo (-r) r) ∧
      (∀ z, g (z, 0) = u z) ∧
      (∀ t ∈ Set.Ioo (-r) r, IsFastPlane H J (fun z => g (z, t)) ∧
        IsNondegenerateEnd H (fun z => g (z, t)) cylInf P 1 ∧
        IsEmbeddedPlane (fun z => g (z, t)) ∧ IsCylCloseTo H ε (fun z => g (z, t)) u) ∧
      (∀ c ∈ Set.Ioo (-r) r, ∀ t ∈ Set.Ioo (-r) r, ∀ c' ∈ Set.Ioo (-r) r, ∀ t' ∈ Set.Ioo (-r) r,
        Set.range (shiftA c (fun z => g (z, t))) = Set.range (shiftA c' (fun z => g (z, t'))) →
          c = c' ∧ t = t') ∧
      ∀ z, ∀ t ∈ Set.Ioo (-r) r, ∀ (Δ : ℂ) (δt lam : ℝ),
        fderiv ℝ g (z, t) (Δ, δt) + lam • g (z, t) = 0 → Δ = 0 ∧ δt = 0 ∧ lam = 0 := by
  sorry

end FiniteEnergyPlane
