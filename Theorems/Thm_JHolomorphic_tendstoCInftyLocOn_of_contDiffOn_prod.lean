import Definitions.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

section




set_option autoImplicit false

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

private theorem midp_contDiffOn_iteratedFDeriv {Λ X Y : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Λ → X → Y) (O : Set X) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun q : Λ × X => G q.1 q.2) (univ ×ˢ O)) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun q : Λ × X => iteratedFDeriv ℝ m (G q.1) q.2) (univ ×ˢ O) := by
  have hopen : IsOpen (univ ×ˢ O : Set (Λ × X)) := isOpen_univ.prod hO
  induction m with
  | zero =>
    have : (fun q : Λ × X => iteratedFDeriv ℝ 0 (G q.1) q.2) =
        fun q => (continuousMultilinearCurryFin0 ℝ X Y).symm (G q.1 q.2) := by
      funext q; rw [iteratedFDeriv_zero_eq_comp]; rfl
    rw [this]
    exact ContDiff.comp_contDiffOn (continuousMultilinearCurryFin0 ℝ X Y).symm.contDiff hG
  | succ m ih =>
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun q : Λ × X => iteratedFDeriv ℝ m (G q.1) q.2))
        (univ ×ˢ O) := ih.fderiv_of_isOpen hopen (le_of_eq (by norm_cast))
    have hR : ContDiffOn ℝ ∞ (fun q : Λ × X =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) Y).symm
          ((fderiv ℝ (fun q : Λ × X => iteratedFDeriv ℝ m (G q.1) q.2) q).comp
            (ContinuousLinearMap.inr ℝ Λ X))) (univ ×ˢ O) := by
      have h1 := hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ Λ X))
      exact (LinearIsometryEquiv.contDiff
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) Y).symm).comp_contDiffOn h1
    refine hR.congr fun q hq => ?_
    show iteratedFDeriv ℝ (m + 1) (G q.1) q.2 = _
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    congr 1
    have hdiff : DifferentiableAt ℝ (fun q : Λ × X => iteratedFDeriv ℝ m (G q.1) q.2) q :=
      (ih.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hq)
    have hh : HasFDerivAt (fun x : X => ((q.1, x) : Λ × X)) (ContinuousLinearMap.inr ℝ Λ X) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have hc := (show HasFDerivAt (fun q : Λ × X => iteratedFDeriv ℝ m (G q.1) q.2)
      (fderiv ℝ (fun q : Λ × X => iteratedFDeriv ℝ m (G q.1) q.2) q) (q.1, q.2) from
        hdiff.hasFDerivAt).comp q.2 hh
    exact hc.fderiv

/-- Parameter dependence in `C^∞_loc`. -/
private theorem tendstoCInftyLocOn_of_contDiffOn_prod_aux {Λ X Y : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : Λ → X → Y) (O : Set X) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun q : Λ × X => G q.1 q.2) (univ ×ˢ O)) (p : ℕ → Λ) (p₀ : Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    TendstoCInftyLocOn (fun k => G (p k)) (G p₀) O := by
  intro K hKO hK m
  have hc : ContinuousOn (Function.uncurry fun (p : Λ) (x : X) => iteratedFDeriv ℝ m (G p) x)
      (univ ×ˢ K) :=
    (midp_contDiffOn_iteratedFDeriv G O hO hG m).continuousOn.mono (prod_mono subset_rfl hKO)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod hc (mem_univ p₀) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hp hv] with k hk x hx
  have := hvK (p k) hk x hx
  rw [dist_comm]
  simpa using this

end JHolomorphic

open JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution {Λ X Y : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : Λ → X → Y) (O : Set X) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun q : Λ × X => G q.1 q.2) (univ ×ˢ O)) (p : ℕ → Λ) (p₀ : Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    TendstoCInftyLocOn (fun k => G (p k)) (G p₀) O :=
  tendstoCInftyLocOn_of_contDiffOn_prod_aux G O hO hG p p₀ hp

end

namespace JHolomorphic

open Metric Filter Topology Set
open scoped ContDiff

/-- Dependence on a parameter in `C^∞_loc`. Let `Λ`, `X`, `Y` be real normed spaces, `O ⊆ X` open, and
`G : Λ → X → Y` such that `(p, x) ↦ G p x` is `C^∞` on `Λ × O`. If `p k → p₀`, then `G (p k) → G p₀` in
`C^∞_loc(O)`: every derivative converges uniformly on every compact subset of `O`. -/
theorem tendstoCInftyLocOn_of_contDiffOn_prod {Λ X Y : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (G : Λ → X → Y) (O : Set X) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun q : Λ × X => G q.1 q.2) (univ ×ˢ O)) (p : ℕ → Λ) (p₀ : Λ)
    (hp : Tendsto p atTop (𝓝 p₀)) :
    TendstoCInftyLocOn (fun k => G (p k)) (G p₀) O := by
  first
  | exact _root_.solution G O hO hG p p₀ hp
  | (apply _root_.solution <;> assumption)

end JHolomorphic
