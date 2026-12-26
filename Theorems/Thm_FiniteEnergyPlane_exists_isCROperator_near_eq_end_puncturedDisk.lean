import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_norm_firstOrderOp_le_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_isCRCoeff_near_eq_end_puncturedDisk
import Mathlib.Analysis.InnerProductSpace.Calculus

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem NR_add_op (Γ₀ : Finset ℂ) (E B E' B' : ℂ → ℂ →L[ℝ] ℂ)
    (T M : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (hM : ∀ x : cylW2p Γ₀, ⇑(M x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
      (E' z - E z) ((x : CylJet2 Γ₀).2.1 z ![1]) +
        (cylWeight Γ₀ z • (B' z - B z)) ((x : CylJet2 Γ₀).1 z)) :
    IsCROperator Γ₀ E' B' (T + M) := by
  intro x
  have h0 : ((T + M) x : CylJet1 Γ₀).1 = (T x : CylJet1 Γ₀).1 + (M x : CylJet1 Γ₀).1 := rfl
  rw [h0]
  filter_upwards [Lp.coeFn_add (T x : CylJet1 Γ₀).1 (M x : CylJet1 Γ₀).1, hT x, hM x]
    with z h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]
  abel

private theorem NR_norm_lt {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (T M : F →L[ℝ] G) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (h : ‖M‖ ≤ K * (ε / (2 * K))) : ‖T + M - T‖ < ε := by
  rw [add_sub_cancel_left]
  refine h.trans_lt ?_
  rw [show K * (ε / (2 * K)) = ε / 2 by field_simp]
  linarith

private theorem NR_contDiffOn_cylWeight (Γ₀ : Finset ℂ) (r : ℝ) :
    ContDiffOn ℝ ∞ (cylWeight Γ₀) (ball (0 : ℂ) r \ (Γ₀ : Set ℂ)) := fun z hz => by
  refine ContDiffAt.contDiffWithinAt ?_
  unfold cylWeight
  refine contDiffAt_prod fun ζ hζ => ?_
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => y - ζ) z := by fun_prop
  exact ContDiffAt.norm ℝ hc (sub_ne_zero.2 fun h => hz.2 (by rw [h]; exact hζ))

/-- The perturbed operator for given perturbed coefficients. -/
private theorem NR_exists_op (Γ₀ : Finset ℂ) : ∃ K : ℝ, 0 < K ∧ ∀ (σ : ℤ) (E B E' B' : ℂ → ℂ →L[ℝ] ℂ)
    (δ : ℝ), 0 ≤ δ → IsCRCoeff Γ₀ σ E B → IsCRCoeff Γ₀ σ E' B' →
    (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖E' z - E z‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => E' z - E z) z‖ ≤ δ ∧
        ‖cylWeight Γ₀ z • (B' z - B z)‖ ≤ δ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ (fun z => cylWeight Γ₀ z • (B' z - B z)) z‖ ≤ δ) →
    ∃ M : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀, ‖M‖ ≤ K * δ ∧
      ∀ x : cylW2p Γ₀, ⇑(M x : CylJet1 Γ₀).1 =ᵐ[cylDiskMeasure Γ₀] fun z =>
        (E' z - E z) ((x : CylJet2 Γ₀).2.1 z ![1]) +
          (cylWeight Γ₀ z • (B' z - B z)) ((x : CylJet2 Γ₀).1 z) := by
  refine Exists.elim (exists_norm_firstOrderOp_le_puncturedDisk Γ₀) fun K h =>
    ⟨K, h.1, fun σ E B E' B' δ hδ hEB hEB' hb => ?_⟩
  obtain ⟨-, R, hR, hE, hB, -⟩ := hEB
  obtain ⟨-, R', hR', hE', hB', -⟩ := hEB'
  have hs1 : ball (0 : ℂ) (min R R') \ (Γ₀ : Set ℂ) ⊆ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
    Set.diff_subset_diff_left (ball_subset_ball (min_le_left _ _))
  have hs2 : ball (0 : ℂ) (min R R') \ (Γ₀ : Set ℂ) ⊆ ball (0 : ℂ) R' \ (Γ₀ : Set ℂ) :=
    Set.diff_subset_diff_left (ball_subset_ball (min_le_right _ _))
  exact h.2 (fun z => E' z - E z) (fun z => cylWeight Γ₀ z • (B' z - B z)) (min R R') δ
    (lt_min hR hR') hδ ((hE'.mono hs2).sub (hE.mono hs1))
    ((NR_contDiffOn_cylWeight Γ₀ _).smul ((hB'.mono hs2).sub (hB.mono hs1))) hb

private theorem exists_isCROperator_near_eq_end_puncturedDisk_aux (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (E' B' : ℂ → ℂ →L[ℝ] ℂ) (T' : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀),
      IsCRCoeff Γ₀ σ E' B' ∧ IsCROperator Γ₀ E' B' T' ∧ ‖T' - T‖ < ε ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) := by
  refine Exists.elim (NR_exists_op Γ₀) fun K hK => ?_
  have hδ : 0 < ε / (2 * K) := div_pos hε (mul_pos two_pos hK.1)
  refine Exists.elim (exists_isCRCoeff_near_eq_end_puncturedDisk Γ₀ hΓ₀ σ E B hEB S N hSN
    (ε / (2 * K)) hδ) fun E' h => Exists.elim h fun B' h => ?_
  refine Exists.elim (hK.2 σ E B E' B' (ε / (2 * K)) hδ.le hEB h.1 h.2.1) fun M hM => ?_
  exact ⟨E', B', T + M, h.1, NR_add_op Γ₀ E B E' B' T M hT hM.2, NR_norm_lt T M hK.1 hε hM.1, h.2.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (E' B' : ℂ → ℂ →L[ℝ] ℂ) (T' : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀),
      IsCRCoeff Γ₀ σ E' B' ∧ IsCROperator Γ₀ E' B' T' ∧ ‖T' - T‖ < ε ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) :=
  exists_isCROperator_near_eq_end_puncturedDisk_aux Γ₀ hΓ₀ σ E B hEB T hT S N hSN ε hε

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `T : cylW2p Γ₀ → cylW1p Γ₀` be a real Cauchy–Riemann operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)` on a
punctured disk, asymptotic at each `w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`. Then
arbitrarily close to `T` in operator norm there is an operator `T'` of the same kind, with the same
fibre orientation, which near each puncture is equal to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in the frame `N_{w₀}`. -/
theorem exists_isCROperator_near_eq_end_puncturedDisk (Γ₀ : Finset ℂ)
    (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (E' B' : ℂ → ℂ →L[ℝ] ℂ) (T' : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀),
      IsCRCoeff Γ₀ σ E' B' ∧ IsCROperator Γ₀ E' B' T' ∧ ‖T' - T‖ < ε ∧
      ∀ w₀ ∈ Γ₀, ∃ s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      (E' (cylEndAt w₀ s t)).comp (N w₀ t) =
        (N w₀ t).comp (matVecCLM (CauchyRiemannIndex.J₀ 1)) ∧
      (cylCRCoeff E' B' w₀ (s, t)).comp (N w₀ t) = deriv (N w₀) t +
        (N w₀ t).comp ((matVecCLM (CauchyRiemannIndex.J₀ 1)).comp (matVecCLM (S w₀ t))) := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB T hT S N hSN ε hε
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
