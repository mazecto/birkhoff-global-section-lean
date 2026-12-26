import Definitions.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Adapted chart along a totally real disk. Let `E` be a finite-dimensional real vector space, `J` a
smooth almost complex structure on an open set `W₀ ⊆ E`, `e : ℂ → E` smooth, and `K ⊆ ℂ` compact
with `e(K) ⊆ W₀`, `e` injective on `K`, and, for `z ∈ K`, `De(z)` injective with the plane
`P = De(z)(ℂ)` and `J(e z) P` complementary. Then there are open sets `O ⊆ ℝ⁴` (Euclidean) and
`W ⊆ E` with `e(K) ⊆ W`, mutually inverse smooth maps `Φ : O → W` and `Ψ : W → O` with `Φ(O) ⊆ W₀`
and `DΦ` bijective on `O`, a linear subspace `L ⊆ ℝ⁴` with `Ψ(e(K)) ⊆ L`, and a linear map `J₀` with
`⟪J₀ a, b⟫ = 0` for all `a, b ∈ L`, such that the pulled-back structure
`DΦ(p)⁻¹ J(Φ p) DΦ(p)` equals `J₀` at every `p ∈ O ∩ L`. -/
theorem exists_adaptedChart_of_isCompl_range_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (W₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W₀) (e : ℂ → E) (he : ContDiff ℝ ∞ e)
    (K : Set ℂ) (hK : IsCompact K) (hKW : Set.MapsTo e K W₀) (hinj : Set.InjOn e K)
    (hdinj : ∀ z ∈ K, Function.Injective (fderiv ℝ e z))
    (htr : ∀ z ∈ K, IsCompl (LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] E)).map (J (e z) : E →ₗ[ℝ] E))) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 4))) (W : Set E) (Φ : EuclideanSpace ℝ (Fin 4) → E)
      (Ψ : E → EuclideanSpace ℝ (Fin 4)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ IsOpen W ∧ ContDiffOn ℝ ∞ Φ O ∧ ContDiffOn ℝ ∞ Ψ W ∧
      Set.MapsTo Φ O (W ∩ W₀) ∧ Set.MapsTo Ψ W O ∧ (∀ y ∈ W, Φ (Ψ y) = y) ∧
      (∀ p ∈ O, Ψ (Φ p) = p) ∧ (∀ p ∈ O, Function.Bijective (fderiv ℝ Φ p)) ∧
      e '' K ⊆ W ∧ (∀ z ∈ K, Ψ (e z) ∈ L) ∧
      (∀ p ∈ O, p ∈ L → (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) = J₀) ∧
      ∀ a ∈ L, ∀ b ∈ L, inner ℝ (J₀ a) b = 0 := by
  sorry

end FiniteEnergyPlane
