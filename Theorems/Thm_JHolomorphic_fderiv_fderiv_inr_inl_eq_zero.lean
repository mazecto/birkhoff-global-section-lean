import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Basic

section




namespace JHolomorphic

open Filter Topology
open scoped ContDiff

private theorem fderiv_fderiv_inr_inl_eq_zero_aux {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F × E → G) (z : F) (y : E) (L : E →L[ℝ] G) (hΦ : ContDiffAt ℝ 2 Φ (z, y))
    (hL : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun v => Φ (w, v)) y = L) (a : F) (h : E) :
    fderiv ℝ (fderiv ℝ Φ) (z, y) (0, h) (a, 0) = 0 := by
  have hsymm := hΦ.isSymmSndFDerivAt (by simp)
  rw [hsymm]
  have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (z, y)) (z, y) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hg := (hD.clm_apply (hasFDerivAt_const ((0 : F), h) (z, y))).comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)
  -- the composite is eventually constant
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 Φ (w, y) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := z)).eventually
      (hΦ.eventually (by simp))
  have heq : (fun w => fderiv ℝ Φ (w, y) ((0 : F), h)) =ᶠ[𝓝 z] fun _ => L h := by
    filter_upwards [hev, hL] with w hw hwL
    have hdw : DifferentiableAt ℝ Φ (w, y) := hw.differentiableAt (by norm_num)
    have hc := (hdw.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) w y)).fderiv
    have : fderiv ℝ (fun v => Φ (w, v)) y h = L h := by rw [hwL]
    rw [← this]
    change _ = fderiv ℝ (Φ ∘ fun v => (w, v)) y h
    rw [hc]
    simp
  have h0 : HasFDerivAt (fun w => fderiv ℝ Φ (w, y) ((0 : F), h)) (0 : F →L[ℝ] G) z :=
    (hasFDerivAt_const (L h) z).congr_of_eventuallyEq heq
  have hu := hg.unique h0
  have := congrArg (fun T => T a) hu
  simpa using this

end JHolomorphic

open JHolomorphic

open Filter Topology
open scoped ContDiff

private theorem solution {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F × E → G) (z : F) (y : E) (L : E →L[ℝ] G) (hΦ : ContDiffAt ℝ 2 Φ (z, y))
    (hL : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun v => Φ (w, v)) y = L) (a : F) (h : E) :
    fderiv ℝ (fderiv ℝ Φ) (z, y) (0, h) (a, 0) = 0 :=
  fderiv_fderiv_inr_inl_eq_zero_aux Φ z y L hΦ hL a h

end

namespace JHolomorphic

open Filter Topology
open scoped ContDiff

/-- Let `Φ : F × E → G` be `C²` at `(z, y)` and suppose the partial derivative of `Φ` in the second
variable at `y`, `w ↦ D_v Φ (w, y)`, is constant (equal to `L`) for `w` near `z`. Then the mixed
second derivative `D²Φ (z, y) ((0, h), (a, 0))` vanishes for all `a : F` and `h : E`. -/
theorem fderiv_fderiv_inr_inl_eq_zero {F E G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F × E → G) (z : F) (y : E) (L : E →L[ℝ] G) (hΦ : ContDiffAt ℝ 2 Φ (z, y))
    (hL : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun v => Φ (w, v)) y = L) (a : F) (h : E) :
    fderiv ℝ (fderiv ℝ Φ) (z, y) (0, h) (a, 0) = 0 := by
  first
  | exact _root_.solution Φ z y L hΦ hL a h
  | (apply _root_.solution <;> assumption)

end JHolomorphic
