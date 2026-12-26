import Definitions.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- `C¹` convergence at a boundary point of the disk, from uniform convergence. Let `J_ν → J` in `C^∞_loc` be smooth
almost complex structures on an open set `O` of a finite-dimensional space `E`. Let `f : F → E` be `C^∞`, injective
and immersive on an open set `U`, with `E = P ⊕ J(f y) P` for `P = Df(y) F` at every `y ∈ U`, and let `K ⊆ U` be
compact. Let `|z₀| = 1`, `δ > 0`, and let `u_ν` be `C¹` on `{|z| ≤ 1, |z - z₀| < δ}`, `J_ν`-holomorphic in its
interior, with `u_ν(z) ∈ f(K)` for `|z| = 1`. If `u_ν → v` uniformly there, `v` is continuous and `v z₀ ∈ O`, then
`v` is `C^∞` at `z₀` within the closed unit disk, and `Du_ν(z) → Dv(z₀)` as `ν → ∞` and `z → z₀` in the closed
unit disk, derivatives being taken within the closed unit disk. -/
theorem tendsto_fderivWithin_closedBall_of_totallyReal_boundary {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (htr : ∀ y ∈ U, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E) (v : ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hb : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (hv : ContinuousOn v (closedBall 0 1 ∩ ball z₀ δ))
    (hvO : v z₀ ∈ O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1 ∩ ball z₀ δ)) :
    ContDiffWithinAt ℝ ∞ v (closedBall 0 1) z₀ ∧
      Tendsto (fun q : ℕ × ℂ => fderivWithin ℝ (u q.1) (closedBall 0 1) q.2)
        (atTop ×ˢ 𝓝[closedBall 0 1] z₀) (𝓝 (fderivWithin ℝ v (closedBall 0 1) z₀)) := by
  sorry

end FiniteEnergyPlane
