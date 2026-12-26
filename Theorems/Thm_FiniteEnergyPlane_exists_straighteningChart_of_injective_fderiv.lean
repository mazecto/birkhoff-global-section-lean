import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Local straightening chart for an immersion. Let `E`, `F` be finite-dimensional real vector spaces,
`f : F → E` smooth on an open set `U`, and `y₀ ∈ U` with `Df(y₀)` injective. Then there are an injective
linear map `A : F → E`, open sets `S ∋ A y₀` and `T` of `E`, and smooth maps `Φ : S → T`, `Ψ : T → S`
inverse to each other, with `DΦ` bijective on `S`, such that whenever `A y ∈ S` one has `y ∈ U`,
`Φ (A y) = f y` and `DΦ(A y) ∘ A = Df(y)`. In particular `Ψ` maps the part of `f(U)` near `f(y₀)` that
comes from `A⁻¹(S)` into the linear subspace `A(F)`. -/
theorem exists_straighteningChart_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (y₀ : F) (hy₀ : y₀ ∈ U) (hinj : Function.Injective (fderiv ℝ f y₀)) :
    ∃ (A : F →L[ℝ] E) (Φ Ψ : E → E) (S T : Set E),
      Function.Injective A ∧ IsOpen S ∧ IsOpen T ∧ A y₀ ∈ S ∧
      ContDiffOn ℝ ∞ Φ S ∧ ContDiffOn ℝ ∞ Ψ T ∧ Set.MapsTo Φ S T ∧ Set.MapsTo Ψ T S ∧
      (∀ x ∈ S, Ψ (Φ x) = x) ∧ (∀ x ∈ T, Φ (Ψ x) = x) ∧
      (∀ x ∈ S, Function.Bijective (fderiv ℝ Φ x)) ∧
      ∀ y : F, A y ∈ S → y ∈ U ∧ Φ (A y) = f y ∧ (fderiv ℝ Φ (A y)).comp A = fderiv ℝ f y := by
  sorry

end FiniteEnergyPlane
