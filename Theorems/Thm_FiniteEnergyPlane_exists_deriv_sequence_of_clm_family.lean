import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `S ⊆ V` be a set of unique differentiability, `B ⊆ G` open, `Φ` smooth on `S × B`, and
`L z : Y → G` bounded linear maps, uniformly bounded for `z ∈ S`, such that `z ↦ L z y` is `C¹` on `S`
for every `y` with derivative within `S` equal to `L' z y`, where `L' z` is uniformly bounded. Let `γ` be
smooth on an open `I ⊆ ℝ` with `L z (γ τ) ∈ B`. Then `w 0 (τ, z) = Φ (z, L z (γ τ))` has parameter
derivatives `w k` of every order on `I × S`; each `w k` is continuous on `I × S`, with `C¹` slices whose
derivative within `S` is continuous on `I × S`. -/
theorem exists_deriv_sequence_of_clm_family {V E G Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set V) (hS : UniqueDiffOn ℝ S) (Φ : V × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ B))
    (L : V → Y →L[ℝ] G) (L' : V → Y →L[ℝ] (V →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) S ∧
      ∀ z ∈ S, fderivWithin ℝ (fun z => L z y) S z = L' z y)
    (hLC : ∀ z ∈ S, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ S, L z (γ τ) ∈ B) :
    ∃ w : ℕ → ℝ × V → E, (∀ p, w 0 p = Φ (p.2, L p.2 (γ p.1))) ∧ ∀ k,
      ContinuousOn (w k) (I ×ˢ S) ∧ (∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) S) ∧
      ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun z => w k (p.1, z)) S p.2) (I ×ˢ S) ∧
      ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1 := by
  sorry

end FiniteEnergyPlane
