import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.Def_FiniteEnergyPlane_GraphChart
import Definitions.Def_FiniteEnergyPlane_PuncturedDiskCR
import Definitions.Def_FredholmBanach_Setting
import Theorems.Thm_FiniteEnergyPlane_exists_isCROperator_near_eq_end_puncturedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_rank_ker_coprod_le_one_puncturedDisk
import Theorems.Thm_FredholmBanach_index_add_finrank_le_of_forall_exists_coprod

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem KFR_index_le_of_rank {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : T.IsFredholm) (G : Finset ℂ)
    (h : ∀ ε > 0, ∃ (T' : E →L[ℝ] F) (P : (G → Fin 2 → ℝ) →L[ℝ] F), ‖T' - T‖ < ε ∧
      Module.rank ℝ (P.coprod T').ker ≤ 1) :
    FredholmBanach.index T ≤ 1 - 2 * (G.card : ℤ) := by
  have h1 := FredholmBanach.index_add_finrank_le_of_forall_exists_coprod
    (V := G → Fin 2 → ℝ) T hT 1 (fun ε hε => by
      obtain ⟨T', P, hlt, hP⟩ := h ε hε
      exact ⟨T', P, hlt, Module.finrank_le_of_rank_le (by exact_mod_cast hP)⟩)
  have hV : Module.finrank ℝ (G → Fin 2 → ℝ) = 2 * G.card := by
    simp [Module.finrank_pi_fintype, mul_comm]
  rw [hV] at h1
  push_cast at h1
  linarith

set_option maxHeartbeats 400000 in
private theorem index_le_of_isCROperator_puncturedDisk_aux (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (hF : T.IsFredholm)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    FredholmBanach.index T ≤ 1 - 2 * (Γ₀.card : ℤ) := by
  have : CompleteSpace (cylW2p Γ₀) := by
    unfold cylW2p; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (cylW1p Γ₀) := by
    unfold cylW1p; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine KFR_index_le_of_rank T hF Γ₀ (fun ε hε => ?_)
  have h0 := exists_isCROperator_near_eq_end_puncturedDisk Γ₀ hΓ₀ σ E B hEB T hT S N hSN ε hε
  refine Exists.elim h0 fun E' h0 => Exists.elim h0 fun B' h0 => Exists.elim h0 fun T' h => ?_
  exact Exists.elim (exists_rank_ker_coprod_le_one_puncturedDisk Γ₀ hΓ₀ σ E' B' h.1 T' h.2.1 S N
    (fun w hw => ⟨(hSN w hw).1, (hSN w hw).2.1⟩)
    (fun w hw => ⟨(hSN w hw).2.2.1, (hSN w hw).2.2.2.1, (hSN w hw).2.2.2.2.1⟩)
    h.2.2.2 d k hd hk hsum) fun P hP => ⟨T', P, h.2.2.1, hP⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (hF : T.IsFredholm)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    FredholmBanach.index T ≤ 1 - 2 * (Γ₀.card : ℤ) :=
  index_le_of_isCROperator_puncturedDisk_aux Γ₀ hΓ₀ σ E B hEB T hT hF S N hSN d k hd hk hsum

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Index bound for real Cauchy–Riemann operators on a punctured disk with real boundary values
(compare Hofer–Wysocki–Zehnder (1999), *Properties III*, Lemma 11.1). Let `T : cylW2p Γ₀ → cylW1p Γ₀` be
a Fredholm operator `v ↦ w • (E ∂ₓv - ∂_y v + B v)` with coefficients of fibre orientation `σ = ±1`, asymptotic at each
`w₀ ∈ Γ₀` to `∂ₛ + J₀ ∂ₜ + S_{w₀}(t)` in a frame `N_{w₀}` whose first vector has winding number `d w₀`.
Suppose that every eigenvalue of `-J₀ ∂ₜ - S_{w₀}` of winding number `k w₀` is positive, and that
`∑ (σ d w₀ + k w₀) ≤ 0`. Then the index of `T` is at most `1 - 2 · #Γ₀`. -/
theorem index_le_of_isCROperator_puncturedDisk (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (σ : ℤ) (E B : ℂ → ℂ →L[ℝ] ℂ) (hEB : IsCRCoeff Γ₀ σ E B)
    (T : cylW2p Γ₀ →L[ℝ] cylW1p Γ₀) (hT : IsCROperator Γ₀ E B T) (hF : T.IsFredholm)
    (S : ℂ → ℝ → CauchyRiemannIndex.Mat 1) (N : ℂ → ℝ → CauchyRiemannIndex.Vec 1 →L[ℝ] ℂ)
    (hSN : ∀ w₀ ∈ Γ₀, IsCRAsymptotic E B w₀ (S w₀) (N w₀)) (d k : ℂ → ℤ)
    (hd : ∀ w₀ ∈ Γ₀, HasLoopWind (fun t => N w₀ t (EuclideanSpace.single (Sum.inl 0) 1)) (d w₀))
    (hk : ∀ w₀ ∈ Γ₀, ∀ μ : ℝ, HasLoopEigenWind (S w₀) μ (k w₀) → 0 < μ)
    (hsum : ∑ w₀ ∈ Γ₀, (σ * d w₀ + k w₀) ≤ 0) :
    FredholmBanach.index T ≤ 1 - 2 * (Γ₀.card : ℤ) := by
  first
  | exact _root_.solution Γ₀ hΓ₀ σ E B hEB T hT hF S N hSN d k hd hk hsum
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
