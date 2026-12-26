import Definitions.Def_BirkhoffGlobalSection

open scoped ContDiff

namespace BirkhoffGlobalSection

/-- Let `K ⊂ ℝ⁴` be symmetric and star-shaped with smooth radial function `l`, and let `W` be an odd homogeneous complex function which together
with `z = s₀ + i s₁` is a smooth coordinate system away from the origin. Then `{W ≥ 0} ∩ K` is a smoothly embedded closed disk with boundary
`{W = 0} ∩ K`. It meets its antipodal image only along the boundary, and tangent vectors do not turn `W`. -/
theorem exists_embedded_page_of_homogeneous_coordinate {K : Set Phase} {W : Phase → ℂ} {S : ℂ × ℂ → Phase} {l : Phase → ℝ}
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hS : ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q)
    (hSW : ∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) (hWS : ∀ s, S (⟨s 0, s 1⟩, W s) = s)
    (hom : ∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) (odd : ∀ s, W (-s) = -W s)
    (hl : ∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y)
    (uniq : ∀ (y : Phase) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t)
    (h0 : (0 : Phase) ∉ K) (hsym : ∀ s ∈ K, -s ∈ K) :
    ∃ page : Plane → Phase, (∀ u, page u ∈ K) ∧ (∀ u, ContDiffAt ℝ ∞ page u) ∧ Function.Injective page ∧
      (∀ u, Function.Injective (fderiv ℝ page u)) ∧ page '' unitCircle = {s ∈ K | W s = 0} ∧
      (∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk, (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)) ∧
      (∀ u ∈ openUnitDisk, ∃ r : ℝ, 0 < r ∧ W (page u) = r) ∧
      (∀ s ∈ K, ∀ r : ℝ, 0 < r → W s = r → ∃ u ∈ openUnitDisk, s = page u) ∧
      ∀ (u : Plane) (V : Phase), (starRingEnd ℂ (W (page u)) * fderiv ℝ W (page u) V).im < 0 → V ∉ Set.range (fderiv ℝ page u) := by sorry

end BirkhoffGlobalSection
