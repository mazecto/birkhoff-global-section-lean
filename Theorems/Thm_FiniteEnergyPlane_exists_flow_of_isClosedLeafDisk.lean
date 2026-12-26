import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Let a closed leaf of `e` bound the domain `Ω ∋ z₀` in the disk of radius `r`, as in `IsClosedLeafDisk`. There is a smooth complete flow `Φ` of the plane whose
field `X` is the characteristic field on the disk of radius `r`, which preserves `Ω`, and an ellipse `{|M(z - z₀)| ≤ 1} ⊆ Ω`, `M` triangular with positive diagonal,
which the field crosses outwards and which every orbit in `Ω` meets in its interior. Curves in `closure Ω` are tangent to the field where they are not in `Ω`. -/
theorem exists_flow_of_isClosedLeafDisk (e : ℂ → V 1) (r : ℝ) (σ : ℝ → ℂ) (T : ℝ) (Ω : Set ℂ) (z₀ : ℂ)
    (he : ContDiff ℝ ∞ e) (hD : IsClosedLeafDisk e r σ T Ω z₀) :
    ∃ (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧
      (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧ (∀ z ∈ ball (0 : ℂ) r, X z = charField e z) ∧
      Continuous X ∧ ContDiff ℝ ∞ (fun p : ℝ × ℂ => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t, Φ t z₀ = z₀) ∧ (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) ∧
      (∀ z, z ≠ z₀ → Complex.normSq (M (z - z₀)) ≤ 1 → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) ∧
      (∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ Ω) ∧ (∀ t, ∀ z ∈ Ω, Φ t z ∈ Ω) ∧
      (∀ z ∈ Ω, z ≠ z₀ → ∃ t, Complex.normSq (M (Φ t z - z₀)) < 1) ∧
      (∀ z ∈ closure Ω, charField e z = 0 → z = z₀) ∧
      ∀ c : ℝ → ℂ, (∀ t, c t ∈ closure Ω) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
        ∃ a : ℝ, deriv c t = a • charField e (c t) := by
  sorry

end FiniteEnergyPlane
