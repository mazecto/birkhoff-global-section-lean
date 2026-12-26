import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Theorem 2.5, for a strictly star-shaped level `S = H⁻¹(1) ⊂ ℝ⁴` (in
the coordinates of `HryniewiczCriterion`) and a compatible complex structure `J` on `ξ`. Let `P` be
a periodic Reeb orbit of Conley–Zehnder index at least `3` such that every periodic orbit of period
at most `P.T` is nondegenerate; let `0 < γ` be smaller than every such period and every difference
of two distinct such periods, and suppose `Λ(K, P)` is sequentially compact in `C^∞_loc` for every
compact `K ⊂ V 1 \ {0}` disjoint from the cone `ℝ × x(ℝ)`. If there is an embedded fast
finite-energy plane asymptotic to `P` at `∞`, then for every `l ≥ 1` there is a `C^l` map
`U : ℝ × ℂ → V 1`, `1`-periodic in the first variable, such that
(1) every `U(θ, ·)` is an embedded fast finite-energy plane asymptotic to `P` at `∞`;
(2) `pageMap H U` avoids `x(ℝ)`, maps `[0, 1) × ℂ` bijectively onto `S \ x(ℝ)`, has injective
derivative, and is positive against the Reeb field (`IsPlaneOpenBook`);
(3) every Reeb trajectory `y` with `y 0 ∉ x(ℝ)` meets every leaf `pageMap H U (θ, ·)` at times larger
than any given `n` and at times smaller than any given `n`. -/
theorem exists_fastPlane_open_book (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) :
    let H : V 1 → ℝ := fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))
    ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → ∀ P : ReebOrbit H,
    P.IsCZAtLeast 3 → (∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate) →
    ∀ γ : ℝ, 0 < γ → (∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T) →
    (∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ P.T → Q₂.T ≤ P.T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T|) →
    (∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ)) →
    ∀ u₀ : ℂ → V 1, IsFastPlane H J u₀ → IsNondegenerateEnd H u₀ cylInf P 1 → IsEmbeddedPlane u₀ →
    ∀ l : ℕ, 1 ≤ l → ∃ U : ℝ × ℂ → V 1, IsPlaneOpenBook H J P l U ∧
      ∀ y : ℝ → V 1, IsReebTrajectory H y → y 0 ∉ Set.range P.x → ∀ θ n : ℝ,
      (∃ t > n, y t ∈ Set.range (fun z => pageMap H U (θ, z))) ∧
      (∃ t < n, y t ∈ Set.range (fun z => pageMap H U (θ, z))) := by
  sorry

end FiniteEnergyPlane
