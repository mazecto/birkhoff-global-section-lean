import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_IteratedFDeriv_tendstoUniformlyOn_fderiv

section




namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem tendstoCInftyLocOn_prodMk_fderiv_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O) (fs : ℕ → X → Y)
    (f : X → Y) (hfs : ∀ k, ContDiffOn ℝ ∞ (fs k) O) (hf : ContDiffOn ℝ ∞ f O)
    (hconv : TendstoCInftyLocOn fs f O) :
    TendstoCInftyLocOn (fun k x => (x, fderiv ℝ (fs k) x)) (fun x => (x, fderiv ℝ f x)) O := by
  have key : ∀ g : X → Y, ContDiffOn ℝ ∞ g O → ∀ (m : ℕ), ∀ x ∈ O,
      iteratedFDeriv ℝ m (fun x => (x, fderiv ℝ g x)) x =
        iteratedFDeriv ℝ m (fun x : X => ((x, 0) : X × (X →L[ℝ] Y))) x +
          (ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (fderiv ℝ g) x) := by
    intro g hg m x hx
    have hd : ContDiffAt ℝ m (fderiv ℝ g) x :=
      ((hg.contDiffAt (hO.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).of_le
        (by exact_mod_cast le_top)
    have h1 : ContDiffAt ℝ m (fun x : X => ((x, 0) : X × (X →L[ℝ] Y))) x :=
      contDiffAt_id.prodMk contDiffAt_const
    have h2 : ContDiffAt ℝ m (⇑(ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)) ∘ fderiv ℝ g) x :=
      (ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)).contDiff.contDiffAt.comp x hd
    have e : (fun x => (x, fderiv ℝ g x)) = (fun x : X => ((x, 0) : X × (X →L[ℝ] Y))) +
        (⇑(ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)) ∘ fderiv ℝ g) := by
      ext y <;> simp
    rw [e, iteratedFDeriv_add_apply h1 h2,
      (ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)).iteratedFDeriv_comp_left hd le_rfl]
  intro K hKO hK m
  have h := IteratedFDeriv.tendstoUniformlyOn_fderiv m (hconv K hKO hK (m + 1))
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hC : 0 < ‖ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)‖ + 1 := by positivity
  filter_upwards [h _ (div_pos hε hC)] with k hk x hx
  have hkx := hk x hx
  rw [key f hf m x (hKO hx), key (fs k) (hfs k) m x (hKO hx), dist_add_left, dist_eq_norm]
  rw [dist_eq_norm] at hkx
  have e : (ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fderiv ℝ f) x) -
      (ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fderiv ℝ (fs k)) x) =
      (ContinuousLinearMap.inr ℝ X (X →L[ℝ] Y)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ (fs k)) x) := by
    ext v <;> simp
  rw [e]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans_lt ?_
  rw [lt_div_iff₀ hC] at hkx
  nlinarith [norm_nonneg (iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ (fs k)) x)]

end JHolomorphic

open JHolomorphic

open Filter Topology Set
open scoped ContDiff

private theorem solution {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O) (fs : ℕ → X → Y)
    (f : X → Y) (hfs : ∀ k, ContDiffOn ℝ ∞ (fs k) O) (hf : ContDiffOn ℝ ∞ f O)
    (hconv : TendstoCInftyLocOn fs f O) :
    TendstoCInftyLocOn (fun k x => (x, fderiv ℝ (fs k) x)) (fun x => (x, fderiv ℝ f x)) O :=
  tendstoCInftyLocOn_prodMk_fderiv_aux hO fs f hfs hf hconv

end

namespace JHolomorphic

open Filter Topology Set
open scoped ContDiff

/-- Convergence of first jets. Let `fs k, f : X → Y` be smooth on the open set `O` with `fs k → f` in
`C^∞_loc(O)`. Then `x ↦ (x, D(fs k)(x))` converges to `x ↦ (x, Df(x))` in `C^∞_loc(O)`. -/
theorem tendstoCInftyLocOn_prodMk_fderiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} (hO : IsOpen O) (fs : ℕ → X → Y)
    (f : X → Y) (hfs : ∀ k, ContDiffOn ℝ ∞ (fs k) O) (hf : ContDiffOn ℝ ∞ f O)
    (hconv : TendstoCInftyLocOn fs f O) :
    TendstoCInftyLocOn (fun k x => (x, fderiv ℝ (fs k) x)) (fun x => (x, fderiv ℝ f x)) O := by
  first
  | exact _root_.solution hO fs f hfs hf hconv
  | (apply _root_.solution <;> assumption)

end JHolomorphic
