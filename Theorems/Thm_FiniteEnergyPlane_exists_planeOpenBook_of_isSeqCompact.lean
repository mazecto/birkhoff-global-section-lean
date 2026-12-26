import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_exists_trajectory_return
import Theorems.Thm_FiniteEnergyPlane_exists_page_foliation_of_isSeqCompact
import Theorems.Thm_FiniteEnergyPlane_exists_plane_open_book_of_page_foliation

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem exists_planeOpenBook_of_isSeqCompact_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀) (l : ℕ) (hl : 1 ≤ l) :
    ∃ U : ℝ × ℂ → V 1, IsPlaneOpenBook H J P l U := by
  obtain ⟨y, hy, v, hv, τ, hτ, hret⟩ :=
    exists_trajectory_return H hH J hJ P hcz γ hγ hγT hΛ u₀ hu₀ hu₀P hu₀e
  obtain ⟨L, hL, δ, hδ, U, hU, -⟩ :=
    exists_page_foliation_of_isSeqCompact H hH J hJ P hcz γ hγ hγT hΛ y hy v hv τ hτ hret l hl
  exact exists_plane_open_book_of_page_foliation H hH J hJ P hcz γ y hy l hl L δ hL hδ U hU

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀) (l : ℕ) (hl : 1 ≤ l) :
    ∃ U : ℝ × ℂ → V 1, IsPlaneOpenBook H J P l U :=
  exists_planeOpenBook_of_isSeqCompact_aux H hH J hJ P hcz γ hγ hγT hΛ u₀ hu₀ hu₀P hu₀e l hl

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `P` be a periodic Reeb orbit of Conley–Zehnder index at least `3` on a strictly star-shaped level in
`ℝ⁴`, possibly degenerate, let `0 < γ < P.T`, and suppose that `Λ(K, P)` is sequentially compact in `C^∞_loc` for every
compact `K ⊂ V 1 \ {0}` disjoint from the cone `ℝ × x(ℝ)`. If there is an embedded fast finite-energy plane asymptotic
to `P` at `∞`, then for every `l ≥ 1` there is a `C^l` open book decomposition of the level with binding `P` whose
pages are projections of such planes (`IsPlaneOpenBook`). -/
theorem exists_planeOpenBook_of_isSeqCompact (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3) (γ : ℝ) (hγ : 0 < γ) (hγT : γ < P.T)
    (hΛ : ∀ K : Set (V 1), IsCompact K → (0 : V 1) ∉ K → (∀ y ∈ K, proj H y ∉ Set.range P.x) →
      IsSeqCompactCInftyLoc (embeddedFastPlaneSet H J P K γ))
    (u₀ : ℂ → V 1) (hu₀ : IsFastPlane H J u₀) (hu₀P : IsNondegenerateEnd H u₀ cylInf P 1)
    (hu₀e : IsEmbeddedPlane u₀) (l : ℕ) (hl : 1 ≤ l) :
    ∃ U : ℝ × ℂ → V 1, IsPlaneOpenBook H J P l U := by
  first
  | exact _root_.solution H hH J hJ P hcz γ hγ hγT hΛ u₀ hu₀ hu₀P hu₀e l hl
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
