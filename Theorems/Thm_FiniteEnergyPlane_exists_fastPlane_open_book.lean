import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_exists_trajectory_return
import Theorems.Thm_FiniteEnergyPlane_exists_page_foliation
import Theorems.Thm_FiniteEnergyPlane_exists_plane_open_book_of_page_foliation
import Theorems.Thm_FiniteEnergyPlane_exists_hit_of_isPlaneOpenBook

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem exists_fastPlane_open_book_aux (H₀ : HryniewiczCriterion.R4 → ℝ)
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
  intro H J hJ P hcz hnd γ hγ hγ₁ hγ₂ hΛ u₀ h₁ h₂ h₃ l hl
  have hH : IsStrictlyStarShapedLevel H := (periodicOrbit_bridge H₀).1.2 hH₀
  obtain ⟨y, hy, v, hv, τ, hτ, hret⟩ :=
    exists_trajectory_return H hH J hJ P hcz γ hγ (hγ₁ P le_rfl) hΛ u₀ h₁ h₂ h₃
  obtain ⟨L, hL, δ, hδ, U, hU, -⟩ :=
    exists_page_foliation H hH J hJ P hcz hnd γ hγ hγ₁ hγ₂ hΛ y hy v hv τ hτ hret l hl
  obtain ⟨W, hW⟩ :=
    exists_plane_open_book_of_page_foliation H hH J hJ P hcz γ y hy l hl L δ hL hδ U hU
  exact ⟨W, hW, fun y' hy' hy₀ θ n =>
    exists_hit_of_isPlaneOpenBook H hH J hJ P hcz hnd l hl W hW y' hy' hy₀ θ n⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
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
      (∃ t < n, y t ∈ Set.range (fun z => pageMap H U (θ, z))) :=
  exists_fastPlane_open_book_aux H₀ hH₀

end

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
  first
  | exact _root_.solution H₀ hH₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
