import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_finiteDimensional_ker_isClosed_range_of_isCROperator_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_norm_sub_le_add_of_isCROperator_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_isCompactOperator_restrict_cylW1p
import Theorems.Thm_FredholmBanach_finiteDimensional_coker_of_approx
import Theorems.Thm_FredholmBanach_isFredholm_iff_finiteDimensional

section




namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem isFredholm_of_isCROperator_puncturedDisk_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) :
    T.IsFredholm := by
  have : CompleteSpace (cylW2p Γ₀) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (cylW1p Γ₀) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hs := finiteDimensional_ker_isClosed_range_of_isCROperator_puncturedDisk Γ₀ hΓ₀ σ E B hEB hbd T hT
    S N hSN hnd
  obtain ⟨r, C, hr, hC, h⟩ := exists_norm_sub_le_add_of_isCROperator_puncturedDisk Γ₀ hΓ₀ σ E B hEB hbd T hT
    S N hSN hnd (1 / 8) (by norm_num)
  refine Exists.elim (exists_isCompactOperator_restrict_cylW1p Γ₀ r hr) fun K hK => ?_
  refine (FredholmBanach.isFredholm_iff_finiteDimensional T).2 ⟨hs.1, ?_⟩
  refine FredholmBanach.finiteDimensional_coker_of_approx T hs.2 K hK.1 C fun g => ?_
  refine Exists.elim (h g) fun v hv => ⟨v, hv.trans (le_of_eq ?_)⟩
  rw [Lp.norm_def (K g), eLpNorm_congr_ae (hK.2 g)]
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) :
    T.IsFredholm :=
  isFredholm_of_isCROperator_puncturedDisk_aux Γ₀ hΓ₀ σ E B hEB hbd T hT S N hSN hnd

end

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ContDiff ENNReal

/-- **Real Cauchy–Riemann operators on a punctured disk with nondegenerate asymptotics are Fredholm.** Let `T : cylW2p Γ₀ → cylW1p Γ₀` be the operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)`, `w = cylWeight Γ₀`,
where `Γ₀` is a finite subset of the open unit disk, `E, B` are coefficients of fibre orientation `σ`,
and `w^k ‖D^k E‖`, `w^(k+1) ‖D^k B‖` are bounded on the closed unit disk minus `Γ₀` for every `k`. Suppose that at each puncture the operator is asymptotic to `∂ₛ + J₀ ∂ₜ + S(t)` in some frame, and that the
asymptotic operator `-J₀ ∂ₜ - S` is nondegenerate. Then `T` is a Fredholm operator. -/
theorem isFredholm_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (hbd : ∀ k : ℕ, ∃ K : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k E z‖ ≤ K ∧
      cylWeight Γ₀ z ^ (k + 1) * ‖iteratedFDeriv ℝ k B z‖ ≤ K)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀))
    (hnd : ∀ w₀ ∈ Γ₀, CauchyRiemannIndex.IsNondegenerate (S w₀)) :
    T.IsFredholm := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB hbd T hT S N hSN hnd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
