import Definitions.Def_FiniteEnergyPlane_DiskFoliation

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Small exact perturbations of the characteristic field of an immersed disk. Let `e` immerse the disk of radius `ρ` into the strictly star-shaped
level `S`, let `1 < r < ρ`, let `h p` be a smooth family of functions with support in a compact subset `K` of the ball of radius `r` and `h 0 = 0`, and let
`k`, `ε > 0` be given. For all `p` near `0` there is an immersed disk `e'` of radius `r`, equal to `e` near every point off `K`, `ε`-close to `e` in `C^k`, and
injective if `e` is, with `charField e' = charField e + (∂ₜ(h p), -∂ₛ(h p))`. -/
theorem eventually_exists_immersedDisk_charField_add (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsImmersedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : P → ℂ → ℝ)
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) (hh0 : ∀ z, h 0 z = 0) (K : Set ℂ)
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ p, tsupport (h p) ⊆ K) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧
      (Set.InjOn e (ball 0 ρ) → Set.InjOn e' (ball 0 r)) ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      ∀ z, charField e' z = charField e z + (⟨dt (h p) z, -ds (h p) z⟩ : ℂ) := by
  sorry

end FiniteEnergyPlane
