import Definitions.Def_JHolomorphic_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

private theorem exists_eLpNorm_partials_le_halfPlane_of_isCompact_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (L : Submodule ℝ E)
    (S : Set (E →L[ℝ] E)) (hS : IsCompact S)
    (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  have hloc : ∀ A ∈ S, ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ B : E →L[ℝ] E, ‖B - A‖ < δ →
      ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
    intro A hA
    obtain ⟨δ, hδ, C, hC⟩ :=
      exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt p hp L A (hSJ A hA).1 (hSJ A hA).2
    exact ⟨δ, hδ, max C 0, le_max_right _ _, fun B hB ξ h1 h2 h3 h4 h5 h6 =>
      (hC B hB ξ h1 h2 h3 h4 h5 h6).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)⟩
  choose! δ hδ C hC0 hC using hloc
  obtain ⟨t, htS, hcov⟩ := hS.elim_nhds_subcover (fun A => ball A (δ A))
    (fun A hA => ball_mem_nhds A (hδ A hA))
  refine ⟨∑ A ∈ t, C A, fun J₀ hJ₀ ξ h1 h2 h3 h4 h5 h6 => ?_⟩
  obtain ⟨A, hAt, hJA⟩ : ∃ A ∈ t, J₀ ∈ ball A (δ A) := by simpa using hcov hJ₀
  refine (hC A (htS A hAt) J₀ (by rwa [mem_ball, dist_eq_norm] at hJA) ξ h1 h2 h3 h4 h5 h6).trans ?_
  gcongr
  exact Finset.single_le_sum (fun B hB => hC0 B (htS B hB)) hAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

private theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (L : Submodule ℝ E)
    (S : Set (E →L[ℝ] E)) (hS : IsCompact S)
    (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) :=
  exists_eLpNorm_partials_le_halfPlane_of_isCompact_aux p hp L S hS hSJ

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Uniform half-plane `L^p` estimate for `∂ₛ + J₀ ∂ₜ` over a compact family of structures. Let
`L` be a subspace of a finite-dimensional real vector space `E` and `S` a compact set of complex
structures `J₀` on `E` with `E = L ⊕ J₀ L`. Then one constant `C` gives, for every `J₀ ∈ S` and
every compactly supported `ξ`, continuous on `{Im z ≥ 0}`, `C¹` on `H = {Im z > 0}`, with `ξ(x) ∈ L`
on the real axis and partial derivatives in `L^p(H)`, `1 < p`,
`‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ C ‖ξₛ + J₀ ξₜ‖_{L^p(H)}`. -/
theorem exists_eLpNorm_partials_le_halfPlane_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p) (L : Submodule ℝ E)
    (S : Set (E →L[ℝ] E)) (hS : IsCompact S)
    (hSJ : ∀ J₀ ∈ S, J₀.comp J₀ = -ContinuousLinearMap.id ℝ E ∧
      IsCompl L (L.map (J₀ : E →ₗ[ℝ] E))) :
    ∃ C : ℝ, ∀ J₀ ∈ S, ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + J₀ (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  first
  | exact _root_.solution p hp L S hS hSJ
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
