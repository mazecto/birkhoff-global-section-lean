import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `Φ` be the flow of a smooth compactly supported planar field, `p` a periodic point that is not a zero, and `Ω` the bounded domain whose frontier is the orbit of `p`.
If no nonzero point of `Ω` is periodic, then the closed orbit attracts from inside, with `det DΦ_T(p) ≤ 1` for a period `T`, or repels from inside, with `det DΦ_T(p) ≥ 1`. -/
theorem closedOrbit_attracts_or_repels_inside (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T₀ : ℝ) (hT₀ : 0 < T₀) (hpT : Φ T₀ p = p)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hno : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x) :
    ∃ T > 0, Φ T p = p ∧
      (((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ (-t) x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U) ∧
        LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) ≤ 1) ∨
      ((∃ V, IsOpen V ∧ (range fun t => Φ t p) ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ (-t) x) atTop (𝓝ˢ (range fun t => Φ t p))) ∧
        (∀ x ∈ Ω, ∀ y ∈ range fun t => Φ t p, ¬ MapClusterPt y atTop fun t => Φ t x) ∧
        (∀ U ∈ 𝓝ˢ (range fun t => Φ t p), ∀ y ∈ range fun t => Φ t p, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ (-t) x ∈ U) ∧
        1 ≤ LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ))) := by
  sorry

end FiniteEnergyPlane
