import Definitions.Def_FiniteEnergyPlane_OpenBook

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Hryniewicz (Trans. AMS 2012), Lemma 7.7. Let `P` be a periodic Reeb orbit of Conley–Zehnder index
at least `3` such that every periodic orbit of period at most `P.T` is nondegenerate; let `0 < γ` be
smaller than every such period and every difference of two distinct such periods, and suppose
`Λ(K, P)` is sequentially compact in `C^∞_loc` for every compact `K ⊂ V 1 \ {0}` disjoint from the
cone `ℝ × x(ℝ)`. Let `y` be a Reeb trajectory and `v ∈ Λ({y 0}, P)` such that `y τ` lies in the image
of `proj H ∘ v` for some `τ > 0`. Then for every `l ≥ 1` there are `L, δ > 0` and a `C^l` family `U`
with `U(0, ·) = v` satisfying `IsPageFoliation`: its leaves at `t = 0` and `t = L` have the same
image, and `(0, L) × ℂ` parametrizes the complement in `S` of this leaf and of `x(ℝ)`. -/
theorem exists_page_foliation (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (hnd : ∀ Q : ReebOrbit H, Q.T ≤ P.T → Q.IsNondegenerate)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : ∀ Q : ReebOrbit H, Q.T ≤ P.T → γ < Q.T)
    (hγ₂ : ∀ Q₁ Q₂ : ReebOrbit H, Q₁.T ≤ P.T → Q₂.T ≤ P.T → Q₁.T ≠ Q₂.T → γ < |Q₁.T - Q₂.T|)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (y : ℝ → V 1) (hy : IsReebTrajectory H y) (v : ℂ → V 1)
    (hv : v ∈ embeddedFastPlaneSet H J P {y 0} γ) (τ : ℝ) (hτ : 0 < τ)
    (hret : y τ ∈ Set.range (fun z => proj H (v z))) (l : ℕ) (hl : 1 ≤ l) :
    ∃ L > 0, ∃ δ > 0, ∃ U : ℝ × ℂ → V 1, IsPageFoliation H J P γ y l L δ U ∧
      ∀ z, U (0, z) = v z := by
  sorry

end FiniteEnergyPlane
