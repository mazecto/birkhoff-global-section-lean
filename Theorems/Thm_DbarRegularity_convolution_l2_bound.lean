import Mathlib.Analysis.Fourier.LpSpace

namespace DbarRegularity

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal NNReal Convolution

/-- **`L²` bound.** If `K ∈ L²(ℝ^d)` has `L²` Fourier transform bounded by `B`, then
`f ↦ ∫ K(· - y) f(y) dy` maps `L²` to `L²` with norm at most `B`. -/
theorem convolution_l2_bound {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℂ) (hK : MemLp K 2 volume) (B : ℝ)
    (hB : ∀ᵐ ξ, ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hK.toLp K) ξ‖ ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume) :
    MemLp (fun x => ∫ y, K (x - y) * f y) 2 volume ∧
      eLpNorm (fun x => ∫ y, K (x - y) * f y) 2 volume ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by sorry

end DbarRegularity
