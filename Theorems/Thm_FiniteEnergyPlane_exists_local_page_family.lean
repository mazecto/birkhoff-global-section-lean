import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemmas 7.2 and 7.3. Let `P` be a periodic Reeb orbit of
Conley–Zehnder index at least `3`, `y` a Reeb trajectory and `u₀ ∈ Λ({y t₀}, P)`. For every `l ≥ 1`
there are `ε > 0` and a `C^l` family `U` on `(t₀ - ε, t₀ + ε) × ℂ` with `U(t₀, ·) = u₀` and
`U(t, ·) ∈ Λ({y t}, P)` such that:
(1) `pageMap H U` is injective with injective derivative there, and avoids `x(ℝ)`;
(2) if embedded fast finite-energy planes `vₖ` asymptotic to `P` at `∞` converge to `u₀` in
`C^∞_loc`, then there are `Aₖ → 1`, `Bₖ → 0`, `rₖ → 0` and `tₖ → t₀` such that
`U(tₖ, z) = (rₖ · vₖ)(Aₖ z + Bₖ)` for all `z` and all large `k`. -/
theorem exists_local_page_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (t₀ : ℝ) (u₀ : ℂ → V 1) (hu₀ : u₀ ∈ embeddedFastPlaneSet H J P {y t₀} γ)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ U : ℝ × ℂ → V 1, IsPageFamilyOn H J P γ y l (ball t₀ ε) U ∧
      (∀ z, U (t₀, z) = u₀ z) ∧
      Set.InjOn (pageMap H U) (ball t₀ ε ×ˢ Set.univ) ∧
      (∀ p ∈ ball t₀ ε ×ˢ (Set.univ : Set ℂ),
        Function.Injective (fderiv ℝ (pageMap H U) p) ∧ pageMap H U p ∉ Set.range P.x) ∧
      ∀ v : ℕ → ℂ → V 1,
        (∀ k, IsFastPlane H J (v k) ∧ IsNondegenerateEnd H (v k) cylInf P 1 ∧
          IsEmbeddedPlane (v k)) →
        JHolomorphic.TendstoCInftyLocOn v u₀ Set.univ →
        ∃ (A B : ℕ → ℂ) (r t : ℕ → ℝ), Tendsto A atTop (𝓝 1) ∧ Tendsto B atTop (𝓝 0) ∧
          Tendsto r atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 t₀) ∧
          ∀ᶠ k in atTop, t k ∈ ball t₀ ε ∧
            ∀ z, U (t k, z) = shiftA (r k) (v k) (A k * z + B k) := by
  sorry

end FiniteEnergyPlane
