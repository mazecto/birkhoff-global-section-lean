import Mathlib.Analysis.Fourier.LpSpace

namespace DbarRegularity

open MeasureTheory FourierTransform
open scoped ENNReal

/-- For `g ∈ L¹ ∩ L²` on a finite-dimensional real inner product space, the Fourier transform of
`g` as an element of `L²` agrees almost everywhere with the Fourier integral
`𝓕 g ξ = ∫ e^{-2πi⟪x, ξ⟫} g x dx`. -/
theorem fourierTransformL2_ae_eq_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E → ℂ) (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (Lp.fourierTransformₗᵢ E ℂ (hg2.toLp g) : E → ℂ) =ᵐ[volume] 𝓕 g := by sorry

end DbarRegularity
