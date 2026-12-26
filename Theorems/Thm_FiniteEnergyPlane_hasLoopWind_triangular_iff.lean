import Definitions.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

/-- An upper-triangular loop of real `2 × 2` matrices with positive diagonal, `[[a, b], [0, d]]`
with `a, d > 0`, acting on `ℂ = ℝ²` (`q + i p ↦ (a q + b p) + i d p`), preserves winding numbers
of loops in `ℂ \ {0}`. -/
theorem hasLoopWind_triangular_iff {a b d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) (hap : Function.Periodic a 1) (hbp : Function.Periodic b 1)
    (hdp : Function.Periodic d 1) (ha0 : ∀ t, 0 < a t) (hd0 : ∀ t, 0 < d t) {z : ℝ → ℂ}
    (hz : Continuous z) (hzp : Function.Periodic z 1) (hz0 : ∀ t, z t ≠ 0) (k : ℤ) :
    HasLoopWind (fun t => ((a t * (z t).re + b t * (z t).im : ℝ) : ℂ) +
        ((d t * (z t).im : ℝ) : ℂ) * Complex.I) k ↔ HasLoopWind z k := by
  sorry

end FiniteEnergyPlane
