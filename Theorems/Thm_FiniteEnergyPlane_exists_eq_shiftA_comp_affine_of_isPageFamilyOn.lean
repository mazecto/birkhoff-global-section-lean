import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.3 (3), for an arbitrary family. Let `P` be a periodic
Reeb orbit of Conley–Zehnder index at least `3`, `y` a Reeb trajectory, `I ⊆ ℝ` open, `U` a `C^l`
family (`l ≥ 1`) on `I × ℂ` with `U(t, ·) ∈ Λ({y t}, P)` for `t ∈ I`, and `t₀ ∈ I`. If embedded
fast finite-energy planes `vₖ` asymptotic to `P` at `∞` converge to `U(t₀, ·)` in `C^∞_loc`, then
there are `Aₖ → 1`, `Bₖ → 0`, `rₖ → 0` and `tₖ → t₀` such that, for all large `k`, `tₖ ∈ I` and
`U(tₖ, z) = (rₖ · vₖ)(Aₖ z + Bₖ)` for every `z`. -/
theorem exists_eq_shiftA_comp_affine_of_isPageFamilyOn (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (y : ℝ → V 1) (hy : IsReebTrajectory H y)
    (l : ℕ) (hl : 1 ≤ l) (I : Set ℝ) (hI : IsOpen I) (U : ℝ × ℂ → V 1)
    (hU : IsPageFamilyOn H J P γ y l I U) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (v : ℕ → ℂ → V 1)
    (hv : ∀ k, IsFastPlane H J (v k) ∧ IsNondegenerateEnd H (v k) cylInf P 1 ∧
      IsEmbeddedPlane (v k))
    (hvlim : JHolomorphic.TendstoCInftyLocOn v (fun z => U (t₀, z)) Set.univ) :
    ∃ (A B : ℕ → ℂ) (r t : ℕ → ℝ), Tendsto A atTop (𝓝 1) ∧ Tendsto B atTop (𝓝 0) ∧
      Tendsto r atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 t₀) ∧
      ∀ᶠ k in atTop, t k ∈ I ∧ ∀ z, U (t k, z) = shiftA (r k) (v k) (A k * z + B k) := by
  sorry

end FiniteEnergyPlane
