import Definitions.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Let `w` be a `C²` map of the `(s, t)`-plane to a normed space `E` with
`∂ₛw = Z(w) ζ + α R(w)` and `∂ₜw = Z(w) J₀ζ + β R(w)` near `q`, where `Z` is a field of linear maps
`F → E`, `R` is a vector field on `E`, `α, β` are functions, `ζ` is an `F`-valued map, and
`J₀² = -1` on `F`. Let `K : E → F` be linear with `K Z(w(q)) = id` and `K R(w(q)) = 0`. Then at `q`
the map `ζ` satisfies the linear Cauchy–Riemann equation
`∂ₛζ + J₀ ∂ₜζ = J₀ (K (DZ ∂ₛw) J₀ζ + β K DR Z ζ - K (DZ ∂ₜw) ζ - α K DR Z J₀ζ)`. -/
theorem crOp_eq_zero_of_frame_coordinates {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (J₀ : F →L[ℝ] F) (hJ₀ : ∀ a, J₀ (J₀ a) = -a)
    (Z : E → F →L[ℝ] E) (R : E → E) (w : ℝ × ℝ → E) (ζ : ℝ × ℝ → F) (α β : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) (hw : ContDiffAt ℝ 2 w q) (hZ : DifferentiableAt ℝ Z (w q))
    (hR : DifferentiableAt ℝ R (w q)) (hζ : DifferentiableAt ℝ ζ q)
    (hα : DifferentiableAt ℝ α q) (hβ : DifferentiableAt ℝ β q)
    (hs : ∀ᶠ p in 𝓝 q, fderiv ℝ w p (1, 0) = Z (w p) (ζ p) + α p • R (w p))
    (ht : ∀ᶠ p in 𝓝 q, fderiv ℝ w p (0, 1) = Z (w p) (J₀ (ζ p)) + β p • R (w p))
    (K : E →L[ℝ] F) (hKZ : ∀ a, K (Z (w q) a) = a) (hKR : K (R (w q)) = 0) :
    fderiv ℝ ζ q (1, 0) + J₀ (fderiv ℝ ζ q (0, 1)) -
      J₀ (K (fderiv ℝ Z (w q) (fderiv ℝ w q (1, 0)) (J₀ (ζ q))) +
        β q • K (fderiv ℝ R (w q) (Z (w q) (ζ q))) -
        K (fderiv ℝ Z (w q) (fderiv ℝ w q (0, 1)) (ζ q)) -
        α q • K (fderiv ℝ R (w q) (Z (w q) (J₀ (ζ q))))) = 0 := by
  sorry

end FiniteEnergyPlane
