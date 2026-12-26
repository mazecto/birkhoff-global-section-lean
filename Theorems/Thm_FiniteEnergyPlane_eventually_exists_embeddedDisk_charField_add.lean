import Definitions.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Exact changes of the characteristic field with `C^k` control. Let `e` embed the disk of radius `ρ` into `S`, let `1 < r < ρ`, and let
`h p`, `p ∈ P`, be a smooth family of functions on `ℂ` with `h 0 = 0`, all supported in one compact subset `K` of the open disk of radius `r`.
For every `k` and `ε > 0` and all `p` close to `0` there is a disk `e'`, embedded on the disk of radius `r` and equal to `e` near every point
off `K`, such that all derivatives of `e' - e` of order at most `k` are bounded by `ε` and the characteristic field of `e'` is
`charField e + (∂ₜ(h p), -∂ₛ(h p))`. -/
theorem eventually_exists_embeddedDisk_charField_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : P → ℂ → ℝ)
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) (hh0 : ∀ z, h 0 z = 0) (K : Set ℂ)
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ p, tsupport (h p) ⊆ K) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ e' : ℂ → V 1, IsEmbeddedDisk H e' r ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      ∀ z, charField e' z = charField e z + (⟨dt (h p) z, -ds (h p) z⟩ : ℂ) := by
  sorry

end FiniteEnergyPlane
