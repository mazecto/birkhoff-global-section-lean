import Definitions.Def_FiniteEnergyPlane_QMember
import Definitions.Def_FiniteEnergyPlane_Tube
import Definitions.Def_FiniteEnergyPlane_TubeFamily
import Theorems.Thm_FiniteEnergyPlane_exists_isSlopeWeight
import Theorems.Thm_FiniteEnergyPlane_exists_isLeftCutoff
import Theorems.Thm_FiniteEnergyPlane_normalCoeff_of_isStdTubeStructure
import Theorems.Thm_FiniteEnergyPlane_crApply_bijective_of_window
import Theorems.Thm_FiniteEnergyPlane_crApply_slope_bijective
import Theorems.Thm_FiniteEnergyPlane_qMap_smooth_of_isStdTubeStructure
import Theorems.Thm_FiniteEnergyPlane_exists_smooth_qPoint_rep
import Theorems.Thm_FiniteEnergyPlane_exists_norm_qMember_le
import Theorems.Thm_FiniteEnergyPlane_exists_contDiff_qMember_of_ae_qPoint_eq_zero
import Theorems.Thm_FiniteEnergyPlane_exists_lipschitz_qPoint_sub_of_weighted_bound

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

namespace CJN

private theorem qLin_dec (Λ : QDom →L[ℝ] LpCyl 1 4 × LpCyl 1 4) (a : ↥(W1p 4 1)) (c : ℂ) (n : ↥(W1p 4 1)) :
    Λ (a, c, n) = Λ (a, 0, 0) + Λ (0, c, 0) + Λ (0, 0, n) := by
  rw [← map_add, ← map_add]
  congr 1
  simp

private theorem qLin_zero (Λ : QDom →L[ℝ] LpCyl 1 4 × LpCyl 1 4) : Λ ((0 : ↥(W1p 4 1)), (0 : ℂ), (0 : ↥(W1p 4 1))) = 0 := map_zero Λ

/-- An upper-triangular derivative with surjective diagonal blocks is surjective. -/
private theorem qLin_surjective (Λ : QDom →L[ℝ] LpCyl 1 4 × LpCyl 1 4) (hT0 : ∀ ζ : ↥(W1p 4 1), (Λ (ζ, 0, 0)).2 = 0)
    (hTs : ∀ f, ∃ ζ : ↥(W1p 4 1), (Λ (ζ, 0, 0)).1 = f)
    (hNs : ∀ f, ∃ ζ : ↥(W1p 4 1), (Λ (0, 0, ζ)).2 = f) : Function.Surjective Λ := by
  intro y
  obtain ⟨n, hn⟩ := hNs y.2
  obtain ⟨a, ha⟩ := hTs (y.1 - (Λ (0, 0, n)).1)
  refine ⟨(a, 0, n), ?_⟩
  rw [qLin_dec, qLin_zero, add_zero]
  refine Prod.ext ?_ ?_
  · simp [ha]
  · simp [hT0, hn]


private lemma cToVec_inj {a b : ℂ} (h : cToVec a = cToVec b) : a = b := by
  apply Complex.ext
  · simpa [cToVec] using congrArg (fun v : Vec 1 => v (Sum.inl 0)) h
  · simpa [cToVec] using congrArg (fun v : Vec 1 => v (Sum.inr 0)) h

private lemma toLp_eq {f : ℝ × ℝ → Vec 1} (g : LpCyl 1 4) (h : (g : ℝ × ℝ → Vec 1) =ᵐ[cylMeasure] f) : toLpOrZero f = g := by
  have hf : MemLp f 4 cylMeasure := (memLp_congr_ae h).1 (Lp.memLp g)
  rw [toLpOrZero, dif_pos hf]
  exact Lp.ext (hf.coeFn_toLp.trans h.symm)

set_option maxHeartbeats 8000000 in
private theorem main (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b J Jinf Sinf)
    (lam δ : ℝ) (hlam : lam < δ) (hδ : δ < 0) (hδe : ∀ e, ¬ IsLoopEigen Sinf δ e)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε > 0, ∃ η > 0, ∀ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      JHolomorphic.IsAlmostComplexOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G ∧ JHolomorphic.IsJHolomorphicOn J' univ G ∧
        (∀ z, (G z).2 ∈ ball (0 : ℂ) ρ) ∧
        (∀ z, ‖(G z).1 - z‖ ≤ ε * (1 + ‖z‖) ^ (1 - κ)) ∧
        ∀ z, ‖(G z).2‖ ≤ ε * (1 + ‖z‖) ^ (δ / (2 * π)) := by
  haveI : CompleteSpace ↥(W1p 4 1) := by
    unfold W1p
    exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hpi := Real.pi_pos
  have hm : max δ (-(2 * π)) < 0 := max_lt hδ (by linarith)
  have hmle : -(2 * π) ≤ max δ (-(2 * π)) := le_max_right _ _
  set δT : ℝ := max δ (-(2 * π)) / 2 with hδTdef
  have hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0 := ⟨by linarith, by linarith⟩
  have hbT : 2 * π + δT ∈ Set.Ioo 0 (2 * π) := ⟨by linarith, by linarith⟩
  have hπ : π ∈ Set.Ioo 0 (2 * π) := ⟨hpi, by linarith⟩
  obtain ⟨χT, hχT⟩ := exists_isSlopeWeight π (2 * π + δT)
  obtain ⟨χN, hχN⟩ := exists_isSlopeWeight π δ
  obtain ⟨β, hβ⟩ := exists_isLeftCutoff
  obtain ⟨hSs, hSper, hSinf', hSas, hA⟩ :=
    normalCoeff_of_isStdTubeStructure ρ b hρ hb J Jinf Sinf hstd
  have hstd' := hstd
  unfold IsStdTubeStructure at hstd'
  have hL := crApply_bijective_of_window 4 (by norm_num) (by norm_num) Sinf hstd'.2.2.2.2.2.2.1 hSinf' δ hδe
    hwin (normalCoeff J) hSs hSper b hb hSas hA χN hχN
  have hT := crApply_slope_bijective 4 (by norm_num) (by norm_num) π (2 * π + δT) hπ hbT χT hχT.1 hχT.2.1 hχT.2.2
  obtain ⟨-, -, -, hq0, hΛT, hΛN⟩ :=
    qMap_smooth_of_isStdTubeStructure ρ b hρ hb J Jinf Sinf hstd δ δT hδ hδT χT χN β hχT hχN hβ
  obtain ⟨ε₁, hε₁, F, hF, hFr⟩ := exists_smooth_qPoint_rep ρ b hρ hb J Jinf Sinf hstd δ δT hδ hδT χT χN β hχT hχN hβ
  obtain ⟨ε₂, hε₂, KN, hKN, hN⟩ := exists_lipschitz_qPoint_sub_of_weighted_bound ρ lam δ δT hρ hlam hδ hδT χT χN β hχT hχN hβ
  obtain ⟨ε₃, hε₃, hreg⟩ := exists_contDiff_qMember_of_ae_qPoint_eq_zero ρ hρ δ (2 * π + δT) hδ χT χN β hχT hχN hβ
  obtain ⟨Kq, hKq, hbd⟩ := exists_norm_qMember_le δ δT hδ hδT χT χN β hχT hχN hβ
  have hqF : ∀ x ∈ ball (0 : QDom) ε₁, qMap J χT χN β x = F x := fun x hx =>
    Prod.ext (toLp_eq _ (hFr x hx).1) (toLp_eq _ (hFr x hx).2)
  have hF0 : F 0 = 0 := by rw [← hqF 0 (mem_ball_self hε₁), hq0]
  have hder : fderiv ℝ (qMap J χT χN β) 0 = fderiv ℝ F 0 :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (ball_mem_nhds _ hε₁) hqF)
  rw [hder] at hΛT hΛN
  have hstrict : HasStrictFDerivAt F (fderiv ℝ F 0) 0 := hF.contDiffAt.hasStrictFDerivAt (by simp)
  generalize fderiv ℝ F 0 = Λ at hΛT hΛN hstrict
  have hsurj : Function.Surjective Λ := by
    refine qLin_surjective Λ (fun ζ => (hΛT ζ).2) (fun f => ?_) fun f => ?_
    · obtain ⟨w, hw, h⟩ := hT.2 f
      exact ⟨⟨w, hw⟩, Lp.ext (((hΛT ⟨w, hw⟩).1).trans h.symm)⟩
    · obtain ⟨w, hw, h⟩ := hL.2 f
      exact ⟨⟨w, hw⟩, Lp.ext ((hΛN ⟨w, hw⟩).trans h.symm)⟩
  have hrange : (Λ : QDom →ₗ[ℝ] LpCyl 1 4 × LpCyl 1 4).range = ⊤ := LinearMap.range_eq_top.2 hsurj
  set R := Λ.nonlinearRightInverseOfSurjective hrange with hR
  have hRp : 0 < R.nnnorm := Λ.nonlinearRightInverseOfSurjective_nnnorm_pos hrange
  set c : NNReal := R.nnnorm⁻¹ / 4 with hc
  have hcp : 0 < c := by positivity
  have hcR : (R.nnnorm : ℝ)⁻¹ = 4 * c := by rw [hc]; push_cast; ring
  have hcp' : (0 : ℝ) < c := by exact_mod_cast hcp
  obtain ⟨s, hs, hsa⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hcp)
  obtain ⟨ε₄, hε₄, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨-(δT / (2 * π)), neg_pos.2 (div_neg_of_neg_of_pos hδT.2 (by positivity)), fun ε hε => ?_⟩
  set r := min (min (min ε₁ ε₂) (min ε₃ ε₄)) (ε / Kq) / 2 with hr
  have hr' : 0 < min (min (min ε₁ ε₂) (min ε₃ ε₄)) (ε / Kq) := by positivity
  have hr0 : 0 < r := by positivity
  have hrlt : r < min (min (min ε₁ ε₂) (min ε₃ ε₄)) (ε / Kq) := half_lt_self hr'
  simp only [lt_min_iff] at hrlt
  obtain ⟨⟨⟨r1, r2⟩, r3, r4⟩, r5⟩ := hrlt
  refine ⟨min (c / KN) (c * r / KN), by positivity, fun J' hJ' h1 h2 => ?_⟩
  set η := min ((c : ℝ) / KN) (c * r / KN) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : KN * η ≤ c := by
    calc KN * η ≤ KN * (c / KN) := by gcongr; exact min_le_left _ _
      _ = c := by field_simp
  have hη2 : KN * η ≤ c * r := by
    calc KN * η ≤ KN * (c * r / KN) := by gcongr; exact min_le_right _ _
      _ = c * r := by field_simp
  have hJ'c : ContinuousOn J' (univ ×ˢ ball (0 : ℂ) ρ) := hJ'.2.1.continuousOn
  obtain ⟨N, hN0, hNl, hNr⟩ := hN J J' hstd'.1.continuousOn hJ'c η hη0 h1 h2
  have happ : ApproximatesLinearOn (fun x => F x + N x) Λ (closedBall 0 r) (c + c) := by
    intro x hx y hy
    have e1 := hsa x (hball (closedBall_subset_ball r4 hx)) y (hball (closedBall_subset_ball r4 hy))
    have e2 := hNl x (closedBall_subset_ball r2 hx) y (closedBall_subset_ball r2 hy)
    have e3 : F x + N x - (F y + N y) - Λ (x - y) = (F x - F y - Λ (x - y)) + (N x - N y) := by abel
    rw [e3]
    push_cast
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ c * ‖x - y‖ + c * ‖x - y‖ := add_le_add e1 (e2.trans (by gcongr))
      _ = _ := by ring
  have hS := happ.surjOn_closedBall_of_nonlinearRightInverse R hr0.le subset_rfl
  have h0 : (0 : LpCyl 1 4 × LpCyl 1 4) ∈ closedBall (F 0 + N 0) (((R.nnnorm : ℝ)⁻¹ - ((c + c : NNReal) : ℝ)) * r) := by
    rw [mem_closedBall, dist_zero_left, hF0, zero_add, hcR]
    push_cast
    have : 0 ≤ (c : ℝ) * r := by positivity
    linarith
  obtain ⟨x, hx, hx0⟩ := hS h0
  replace hx0 : F x + N x = 0 := hx0
  have hx1 := closedBall_subset_ball r1 hx
  have hx2 := closedBall_subset_ball r2 hx
  have hx3 := closedBall_subset_ball r3 hx
  have hae : ∀ᵐ q ∂cylMeasure, qPoint J' χT χN β x q = 0 := by
    have z1 : (F x).1 + (N x).1 = 0 := congrArg Prod.fst hx0
    have z2 : (F x).2 + (N x).2 = 0 := congrArg Prod.snd hx0
    have y1 := Lp.coeFn_add (F x).1 (N x).1
    have y2 := Lp.coeFn_add (F x).2 (N x).2
    rw [z1] at y1
    rw [z2] at y2
    have key : ∀ a b : ℂ, 0 = cToVec a + cToVec (b - a) → b = 0 := by
      intro a b h
      apply cToVec_inj
      ext i
      have h' := congrArg (fun v : Vec 1 => v i) h
      rcases i with i | i <;> simp [cToVec] at h' ⊢ <;> exact h'.symm
    filter_upwards [y1, y2, (hFr x hx1).1, (hFr x hx1).2, (hNr x hx2).1, (hNr x hx2).2,
      Lp.coeFn_zero (Vec 1) 4 cylMeasure] with q a1 a2 b1 b2 c1 c2 d
    rw [Pi.add_apply, b1, c1, d] at a1
    rw [Pi.add_apply, b2, c2, d] at a2
    exact Prod.ext (key _ _ a1) (key _ _ a2)
  obtain ⟨g1, g2, g3⟩ := hreg J' hJ' x hx3 hae
  have hKx : Kq * ‖x‖ ≤ ε := by
    calc Kq * ‖x‖ ≤ Kq * (ε / Kq) := by gcongr; exact (mem_closedBall_zero_iff.1 hx).trans r5.le
      _ = ε := by field_simp
  refine ⟨qMember χT χN β x, g1, g2, g3, fun z => ?_, fun z => ?_⟩
  · rw [sub_neg_eq_add]
    exact (hbd x z).1.trans (by gcongr)
  · exact (hbd x z).2.trans (by gcongr)

end CJN

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

private theorem solution (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b J Jinf Sinf)
    (lam δ : ℝ) (hlam : lam < δ) (hδ : δ < 0) (hδe : ∀ e, ¬ IsLoopEigen Sinf δ e)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε > 0, ∃ η > 0, ∀ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      JHolomorphic.IsAlmostComplexOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G ∧ JHolomorphic.IsJHolomorphicOn J' univ G ∧
        (∀ z, (G z).2 ∈ ball (0 : ℂ) ρ) ∧
        (∀ z, ‖(G z).1 - z‖ ≤ ε * (1 + ‖z‖) ^ (1 - κ)) ∧
        ∀ z, ‖(G z).2‖ ≤ ε * (1 + ‖z‖) ^ (δ / (2 * π)) :=
  CJN.main ρ b hρ hb J Jinf Sinf hstd lam δ hlam hδ hδe hwin

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- Pseudoholomorphic planes near `z ↦ (z, 0)` for structures near a standard tube structure. Let `J` be a standard tube
structure whose asymptotic loop has a winding window at `δ < 0`, and `lam < δ`. For every `ε > 0` there is `η > 0` such that every
smooth almost complex structure `J'` on `ℂ × ball 0 ρ` whose difference to `J` satisfies the weighted pointwise and local Lipschitz
bounds with constant `η` admits a smooth `J'`-holomorphic plane `G : ℂ → ℂ × ball 0 ρ` with
`‖(G z).1 - z‖ ≤ ε (1 + ‖z‖) ^ (1 - κ)` and `‖(G z).2‖ ≤ ε (1 + ‖z‖) ^ (δ / 2π)`; the exponent `κ > 0` does not depend on `ε`. -/
theorem exists_jbar_plane_of_weighted_close (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b J Jinf Sinf)
    (lam δ : ℝ) (hlam : lam < δ) (hδ : δ < 0) (hδe : ∀ e, ¬ IsLoopEigen Sinf δ e)
    (hwin : ∀ (μ : ℝ) (k : ℤ), HasLoopEigenWind Sinf μ k → (μ < δ ∧ k ≤ 0) ∨ (δ < μ ∧ 1 ≤ k)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε > 0, ∃ η > 0, ∀ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      JHolomorphic.IsAlmostComplexOn J' (univ ×ˢ ball (0 : ℂ) ρ) →
      (∀ z w : ℂ, ‖w‖ < ρ → ∀ a b : ℂ,
        ‖((J' - J) (z, w) (a, b)).1‖ / (1 + ‖z‖) + ‖((J' - J) (z, w) (a, b)).2‖ ≤
          η * (((1 + ‖z‖) ^ (lam / (2 * π)) + ‖w‖) * (‖a‖ / (1 + ‖z‖)) + ‖b‖)) →
      (∀ z w z' w' : ℂ, ‖w‖ < ρ → ‖w'‖ < ρ → ‖z - z'‖ ≤ (1 + ‖z‖) / 2 → ∀ a b : ℂ,
        ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).1‖ / (1 + ‖z‖) +
            ‖(((J' - J) (z, w) - (J' - J) (z', w')) (a, b)).2‖ ≤
          η * ((((1 + ‖z‖) ^ (lam / (2 * π)) + (‖w‖ + ‖w'‖)) * (‖z - z'‖ / (1 + ‖z‖)) + ‖w - w'‖) *
              (‖a‖ / (1 + ‖z‖)) + (‖z - z'‖ / (1 + ‖z‖) + ‖w - w'‖) * ‖b‖)) →
      ∃ G : ℂ → ℂ × ℂ, ContDiff ℝ ∞ G ∧ JHolomorphic.IsJHolomorphicOn J' univ G ∧
        (∀ z, (G z).2 ∈ ball (0 : ℂ) ρ) ∧
        (∀ z, ‖(G z).1 - z‖ ≤ ε * (1 + ‖z‖) ^ (1 - κ)) ∧
        ∀ z, ‖(G z).2‖ ≤ ε * (1 + ‖z‖) ^ (δ / (2 * π)) := by
  first
  | exact _root_.solution ρ b hρ hb J Jinf Sinf hstd lam δ hlam hδ hδe hwin
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
