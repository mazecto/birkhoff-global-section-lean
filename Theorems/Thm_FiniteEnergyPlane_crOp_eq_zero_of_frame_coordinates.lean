import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Mathlib

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

namespace FiniteEnergyPlane

private theorem crOp_eq_zero_of_frame_coordinates_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  have hw1 : DifferentiableAt ℝ w q := hw.differentiableAt (by norm_num)
  have hw2 : DifferentiableAt ℝ (fderiv ℝ w) q :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hZw : HasFDerivAt (fun p => Z (w p)) ((fderiv ℝ Z (w q)).comp (fderiv ℝ w q)) q :=
    hZ.hasFDerivAt.comp q hw1.hasFDerivAt
  have hRw : HasFDerivAt (fun p => R (w p)) ((fderiv ℝ R (w q)).comp (fderiv ℝ w q)) q :=
    hR.hasFDerivAt.comp q hw1.hasFDerivAt
  have hJζ : HasFDerivAt (fun p => J₀ (ζ p)) (J₀.comp (fderiv ℝ ζ q)) q :=
    J₀.hasFDerivAt.comp q hζ.hasFDerivAt
  have d1 := (hZw.clm_apply hζ.hasFDerivAt).add (hα.hasFDerivAt.smul hRw)
  have d2 := (hZw.clm_apply hJζ).add (hβ.hasFDerivAt.smul hRw)
  have e1 : fderiv ℝ (fun p => fderiv ℝ w p (1, 0)) q (0, 1) =
      fderiv ℝ (fderiv ℝ w) q (0, 1) (1, 0) := by
    rw [fderiv_clm_apply hw2 (differentiableAt_const _)]; simp
  have e2 : fderiv ℝ (fun p => fderiv ℝ w p (0, 1)) q (1, 0) =
      fderiv ℝ (fderiv ℝ w) q (1, 0) (0, 1) := by
    rw [fderiv_clm_apply hw2 (differentiableAt_const _)]; simp
  have hsym : fderiv ℝ (fderiv ℝ w) q (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ w) q (1, 0) (0, 1) :=
    (hw.isSymmSndFDerivAt (by simp)) _ _
  have hs' : (fun p => fderiv ℝ w p (1, 0)) =ᶠ[𝓝 q] fun p => Z (w p) (ζ p) + α p • R (w p) := hs
  have ht' : (fun p => fderiv ℝ w p (0, 1)) =ᶠ[𝓝 q]
    fun p => Z (w p) (J₀ (ζ p)) + β p • R (w p) := ht
  rw [← e1, ← e2, hs'.fderiv_eq, ht'.fderiv_eq] at hsym
  have hsym' := congrArg (fun L => K L) hsym
  have f1 := d1.fderiv
  have f2 := d2.fderiv
  simp only [Pi.add_def, Pi.smul_def'] at f1 f2
  rw [f1, f2] at hsym'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, hKZ, hKR, smul_zero, add_zero] at hsym'
  have a1 := hs.self_of_nhds
  have a2 := ht.self_of_nhds
  have b1 : β q • K (fderiv ℝ R (w q) (fderiv ℝ w q (1, 0))) -
      α q • K (fderiv ℝ R (w q) (fderiv ℝ w q (0, 1))) =
      β q • K (fderiv ℝ R (w q) (Z (w q) (ζ q))) -
        α q • K (fderiv ℝ R (w q) (Z (w q) (J₀ (ζ q)))) := by
    rw [a1, a2]
    simp only [map_add, map_smul]
    module
  have h3 : fderiv ℝ ζ q (0, 1) = J₀ (fderiv ℝ ζ q (1, 0)) +
      (K (fderiv ℝ Z (w q) (fderiv ℝ w q (1, 0)) (J₀ (ζ q))) +
        (β q • K (fderiv ℝ R (w q) (fderiv ℝ w q (1, 0))) -
          α q • K (fderiv ℝ R (w q) (fderiv ℝ w q (0, 1)))) -
        K (fderiv ℝ Z (w q) (fderiv ℝ w q (0, 1)) (ζ q))) := by
    have := hsym'
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  rw [b1] at h3
  rw [h3, map_add, hJ₀, sub_eq_zero, ← add_assoc, add_neg_cancel, zero_add]
  congr 1
  abel

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
        α q • K (fderiv ℝ R (w q) (Z (w q) (J₀ (ζ q))))) = 0 :=
  crOp_eq_zero_of_frame_coordinates_aux J₀ hJ₀ Z R w ζ α β q hw hZ hR hζ hα hβ hs ht K hKZ hKR

end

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
  first
  | exact _root_.solution J₀ hJ₀ Z R w ζ α β q hw hZ hR hζ hα hβ hs ht K hKZ hKR
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
