import Definitions.Def_BirkhoffGlobalSection_DynamicalConvexity
import Mathlib



namespace BirkhoffGlobalSection

open Set Filter Topology

namespace BHCF

theorem partial_congr {F G : Phase → ℝ} {x : Phase} (h : F =ᶠ[𝓝 x] fun y => G y + 1) :
    fderiv ℝ F x = fderiv ℝ G x := by
  rw [h.fderiv_eq, fderiv_add_const]

theorem hvf_congr {F G : Phase → ℝ} {x : Phase} (h : F =ᶠ[𝓝 x] fun y => G y + 1) :
    hamiltonianVectorField F x = hamiltonianVectorField G x := by
  simp only [hamiltonianVectorField, partialDerivative, partial_congr h]

end BHCF

open BHCF

theorem isDynamicallyConvexOn_congr_aux {F G : Phase → ℝ} {S : Set Phase}
    (h : ∀ x ∈ S, F =ᶠ[𝓝 x] fun y => G y + 1) (hG : IsDynamicallyConvexOn G S) :
    IsDynamicallyConvexOn F S := by
  intro x T hx Y hY0 hY v hv hv0 θ hθ hpol
  obtain ⟨hT, hxS, hxd, hxT⟩ := hx
  have hev : ∀ t, hamiltonianVectorField F =ᶠ[𝓝 (x t)] hamiltonianVectorField G := fun t => by
    filter_upwards [(h _ (hxS t)).eventually_nhds] with y hy
    exact hvf_congr hy
  have hgr : ∀ t, TangentialHessian.grad F (x t) = TangentialHessian.grad G (x t) := fun t => by
    ext i; simp only [TangentialHessian.grad, partialDerivative, partial_congr (h _ (hxS t))]
  refine hG x T ⟨hT, hxS, fun t => ?_, hxT⟩ Y hY0 (fun t => ?_) v ?_ ?_ θ hθ fun t => ?_
  · rw [← (hev t).self_of_nhds]; exact hxd t
  · rw [← (hev t).fderiv_eq]; exact hY t
  · rw [← partial_congr (h _ (hxS 0))]; exact hv
  · rw [← hgr]; exact hv0
  · rw [← hgr]; exact hpol t

end BirkhoffGlobalSection

open BirkhoffGlobalSection

open Filter Topology

theorem solution {F G : Phase → ℝ} {S : Set Phase}
    (h : ∀ x ∈ S, F =ᶠ[𝓝 x] fun y => G y + 1) (hG : IsDynamicallyConvexOn G S) :
    IsDynamicallyConvexOn F S :=
  isDynamicallyConvexOn_congr_aux h hG
