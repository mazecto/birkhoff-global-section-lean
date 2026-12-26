import Mathlib.Analysis.Fourier.LpSpace

namespace DbarRegularity

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal NNReal Convolution

/-- The `L²` bound for `f ∈ L¹ ∩ L²`, up to an error controlled by a compactly supported
continuous approximation `K'` of `K`. -/
theorem eLpNorm_conv_le_aux {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℂ) (hK : MemLp K 2 volume) (B : ℝ)
    (hB : ∀ᵐ ξ, ‖Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hK.toLp K) ξ‖ ≤ B)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (K' : EuclideanSpace ℝ (Fin d) → ℂ) (hK'c : Continuous K') (hK's : HasCompactSupport K')
    (hK'2 : MemLp K' 2 volume) :
    eLpNorm (fun x => ∫ y, K (x - y) * f y) 2 volume ≤
      ENNReal.ofReal B * eLpNorm f 2 volume +
        2 * (eLpNorm (K - K') 2 volume * eLpNorm f 1 volume) := by sorry

end DbarRegularity
