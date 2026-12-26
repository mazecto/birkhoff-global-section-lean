import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Theorems.Thm_FiniteEnergyPlane_IsReebTrajectory_apply_not_mem_range_of_apply_zero
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_integral_liouvilleForm_eq
import Theorems.Thm_HryniewiczCriterion_exists_subseq_tendsto_periodicOrbit
import Theorems.Thm_HryniewiczCriterion_tendsto_action_of_tendsto_periodicOrbit
import Theorems.Thm_HryniewiczCriterion_tendstoUniformlyOn_linearizedXiPath
import Theorems.Thm_HryniewiczCriterion_linearizedXiPath_isSymplecticPath
import Theorems.Thm_HryniewiczCriterion_exists_pos_forall_three_le_czIndexOfPath
import Theorems.Thm_AsymptoticOperator_linearODE_existsUnique

section




namespace FiniteEnergyPlane

open Set Filter Topology Metric
open scoped ContDiff NNReal Real
open HryniewiczCriterion (R4 hamiltonianVectorField)

/-- `ω₀` as a continuous bilinear map. -/
private noncomputable def tnbW : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  let p : Fin (2 * (1 + 1)) → (V 1 →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p 0).smulRight (p 1) - (p 1).smulRight (p 0) + (p 2).smulRight (p 3) - (p 3).smulRight (p 2)

private theorem tnb_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem tnbW_apply (u v : V 1) : tnbW u v = omega0 u v := by
  rw [tnb_omega]; simp [tnbW]

private theorem tnbW_anti (u v : V 1) : tnbW u v = -tnbW v u := by
  rw [tnbW_apply, tnbW_apply, tnb_omega, tnb_omega]; ring

private theorem tnb_clm_apply (L : V 1 →L[ℝ] ℝ) (v : V 1) : L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V 1) = v k • Pi.single k 1 by rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

/-- `ω₀(X_H, v) = -dH(v)`. -/
private theorem tnbW_ham (H : V 1 → ℝ) (y v : V 1) : tnbW (hamVF H y) v = -fderiv ℝ H y v := by
  rw [tnbW_apply, tnb_omega, tnb_clm_apply]
  change _ = -∑ k : Fin 4, (v : Fin 4 → ℝ) k * fderiv ℝ H y (Pi.single k 1)
  rw [Fin.sum_univ_four]
  simp [hamVF, grad, j0]
  ring

private theorem tnb_liouville (x v : V 1) : liouville x v = tnbW x v / 2 := by rw [tnbW_apply]; rfl


/-- `V 1 → R4` as a continuous linear map. -/
private noncomputable def tnbTo : V 1 →L[ℝ] R4 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

/-- `R4 → V 1` as a continuous linear map. -/
private noncomputable def tnbOf : R4 →L[ℝ] V 1 :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.cast (by norm_num) k)

private theorem tnb_hvf (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) (x : R4) :
    hamiltonianVectorField (fun z => H (ofR4 z)) x = toR4 (hamVF H (ofR4 x)) := by
  have hf : ∀ v : R4, fderiv ℝ (fun z : R4 => H (ofR4 z)) x v = fderiv ℝ H (ofR4 x) (ofR4 v) := by
    intro v
    have h1 : HasFDerivAt H (fderiv ℝ H (ofR4 x)) (tnbOf x) :=
      (hH.differentiable (by simp) (ofR4 x)).hasFDerivAt
    have h2 := h1.comp x tnbOf.hasFDerivAt
    exact congrArg (fun L : R4 →L[ℝ] ℝ => L v) h2.fderiv
  have hs : ∀ i : Fin 4, ofR4 (Pi.single i 1) = (Pi.single (i : Fin (2 * (1 + 1))) 1 : V 1) :=
    fun i => rfl
  unfold hamiltonianVectorField HryniewiczCriterion.partialDeriv
  simp only [hf, hs]
  funext k
  fin_cases k <;> simp [toR4, hamVF, j0, grad]


private theorem tnb_liou_ham (H : V 1 → ℝ) (x : V 1) : liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  rw [tnb_liouville, tnbW_anti, tnbW_ham, neg_neg]

/-- Bootstrapping for autonomous equations. -/
private theorem tr_contDiff_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ n : ℕ, ContDiff ℝ n f → ContDiff ℝ n g) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt)
  | succ n ih =>
    have hd : deriv f = g := funext fun t => (hf t).deriv
    have h := contDiff_succ_iff_deriv (𝕜 := ℝ) (f := f) (n := (n : ℕ∞ω))
    push_cast
    refine h.2 ⟨fun t => (hf t).differentiableAt, by simp, ?_⟩
    rw [hd]; exact hg n ih

private theorem tr_contDiff_hvf {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamiltonianVectorField H) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x => HryniewiczCriterion.partialDeriv H x i := fun i =>
    (hH.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h 1).neg
  · exact h 0
  · exact (h 3).neg
  · exact h 2

private theorem tr_contDiff_orbit {H : R4 → ℝ} (hH : ContDiff ℝ ∞ H) (P : HryniewiczCriterion.PeriodicOrbit H) :
    ContDiff ℝ ∞ P.x :=
  tr_contDiff_of_hasDerivAt P.trajectory.1 fun n hn => ((tr_contDiff_hvf hH).of_le (by exact_mod_cast le_top)).comp hn

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem range_subset_aux {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (τ₀ : ℝ) (h : Q.x τ₀ ∈ Set.range P.x) : Set.range Q.x ⊆ Set.range P.x := by
  rintro _ ⟨τ, rfl⟩
  by_contra hne
  have hy : IsReebTrajectory H fun s => Q.x (s + τ) :=
    ⟨fun t => Q.mem _, fun t => (Q.hasDerivAt (t + τ)).comp_add_const t τ⟩
  have := IsReebTrajectory.apply_not_mem_range_of_apply_zero hH P hy (by simpa using hne) (τ₀ - τ)
  exact this (by simpa using h)

private theorem range_eq_aux {n : ℕ} {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (P Q : ReebOrbit H)
    (τ₀ : ℝ) (h : Q.x τ₀ ∈ Set.range P.x) : Set.range Q.x = Set.range P.x := by
  refine (range_subset_aux hH P Q τ₀ h).antisymm ?_
  obtain ⟨τ, hτ⟩ := h
  exact range_subset_aux hH Q P τ ⟨τ₀, hτ.symm⟩

private theorem isCompact_range_aux {n : ℕ} {H : V n → ℝ} (P : ReebOrbit H) : IsCompact (Set.range P.x) := by
  have hc : Continuous P.x := continuous_iff_continuousAt.2 fun t => (P.hasDerivAt t).continuousAt
  have hp : Function.Periodic P.x P.T := P.periodic
  rw [← hp.image_uIcc P.T_pos.ne' 0]
  exact isCompact_uIcc.image hc

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

open HryniewiczCriterion (R4)

private theorem cg_exists_isLinearizedFlow (H : R4 → ℝ) (hS : ContDiff ℝ ∞ H)
    (P : HryniewiczCriterion.PeriodicOrbit H) : ∃ Y, HryniewiczCriterion.IsLinearizedFlow H P.x Y := by
  have hB : Continuous fun t => ContinuousLinearMap.compL ℝ R4 R4 R4
      (fderiv ℝ (HryniewiczCriterion.hamiltonianVectorField H) (P.x t)) := by
    refine (ContinuousLinearMap.continuous _).comp ?_
    exact ((tr_contDiff_hvf hS).continuous_fderiv (by simp)).comp (tr_contDiff_orbit hS P).continuous
  obtain ⟨Y, hY, -⟩ := AsymptoticOperator.linearODE_existsUnique _ hB (ContinuousLinearMap.id ℝ R4)
  exact ⟨Y, hY.1, hY.2⟩

private theorem eventually_isCZAtLeast_three_of_level_tendsto_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T) :
    ∀ᶠ k in atTop, (Ps k).IsCZAtLeast 3 := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop hcon
  simp only [ReebOrbit.IsCZAtLeast] at hbad
  push_neg at hbad
  choose R hR1 hR2 Y hY hcY using hbad
  have hψt := hψ.tendsto_atTop
  set G : R4 → ℝ := fun x => H (ofR4 x) with hG
  set Gs : ℕ → R4 → ℝ := fun j x => Hs (ψ j) (ofR4 x) with hGs
  have hS : HryniewiczCriterion.IsStrictlyStarShapedLevel G := (periodicOrbit_bridge G).1.1 hH
  have hSk : ∀ j, HryniewiczCriterion.IsStrictlyStarShapedLevel (Gs j) := fun j =>
    (periodicOrbit_bridge (Gs j)).1.1 (hHs _)
  have hc : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Gs k)) (iteratedFDeriv ℝ m G) atTop K :=
    fun m K hK u hu => hψt.eventually (hconv K (Set.subset_univ _) hK m u hu)
  have hact : ∀ j, (∫ t in (0 : ℝ)..(R j).T, HryniewiczCriterion.liouvilleForm ((R j).x t) (deriv (R j).x t)) = P.T :=
    fun j => by rw [integral_liouvilleForm_eq, ← hPT (ψ j)]; exact (hR2 j).symm
  obtain ⟨P₁, φ, hφ, hT, hx⟩ := HryniewiczCriterion.exists_subseq_tendsto_periodicOrbit G hS Gs hSk hc R P.T
    fun j => (hact j).le
  have hφt := hφ.tendsto_atTop
  have hc' : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Gs (φ k))) (iteratedFDeriv ℝ m G) atTop K :=
    fun m K hK u hu => hφt.eventually (hc m K hK u hu)
  -- the action of the limit
  have hA := HryniewiczCriterion.tendsto_action_of_tendsto_periodicOrbit G hS.1 (fun j => Gs (φ j)) (fun j => (hSk _).1)
    hc' P₁ (fun j => R (φ j)) hT hx
  simp only [hact] at hA
  have hA1 := tendsto_nhds_unique tendsto_const_nhds hA
  rw [integral_liouvilleForm_eq] at hA1
  -- the image of the limit
  have hmem : ∀ t, ofR4 (P₁.x t) ∈ Set.range P.x := fun t => by
    have h1 : Tendsto (fun j => ofR4 ((R (φ j)).x t)) atTop (𝓝 (ofR4 (P₁.x t))) :=
      (tnbOf.continuous.tendsto _).comp ((tendstoLocallyUniformlyOn_univ.2 hx).tendsto_at (Set.mem_univ t))
    refine (isCompact_range_aux P).isClosed.mem_of_tendsto h1 (Eventually.of_forall fun j => ?_)
    rw [← hPs (ψ (φ j)), hR1 (φ j)]
    exact ⟨t, rfl⟩
  obtain ⟨Q, hQ, -⟩ := ((periodicOrbit_bridge G).2 hS).1 P₁
  have hrange : Set.range P.x = Set.range (fun τ => ofR4 (P₁.x τ)) := by
    have hQ0 : Q.x 0 ∈ Set.range P.x := by
      have : Q.x 0 ∈ Set.range Q.x := ⟨0, rfl⟩
      rw [hQ] at this
      obtain ⟨t, ht⟩ := this
      rw [← ht]; exact hmem t
    rw [← range_eq_aux hH P Q 0 hQ0]
    exact hQ
  obtain ⟨Z, hZ⟩ := cg_exists_isLinearizedFlow G hS.1 P₁
  have h3 := hcz P₁ hrange hA1 Z hZ
  have hU := HryniewiczCriterion.tendstoUniformlyOn_linearizedXiPath G hS (fun j => Gs (φ j)) (fun j => hSk _)
    hc' P₁ (fun j => R (φ j)) hT hx Z hZ (fun j => Y (φ j)) (fun j => hY _)
  obtain ⟨h1, h2, h4⟩ := HryniewiczCriterion.linearizedXiPath_isSymplecticPath G hS P₁ Z hZ
  obtain ⟨ε, hε, hop⟩ := HryniewiczCriterion.exists_pos_forall_three_le_czIndexOfPath _ h1 h2 h4 h3
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
  obtain ⟨g1, g2, g3⟩ := HryniewiczCriterion.linearizedXiPath_isSymplecticPath (Gs (φ j)) (hSk _) (R (φ j))
    (Y (φ j)) (hY _)
  refine absurd (hop _ g1 g2 g3 fun t ht a b => ?_) (not_le.2 (hcY (φ j)))
  have h := hj t ht
  rw [dist_comm, dist_pi_lt_iff hε] at h
  have h' := (dist_pi_lt_iff hε).1 (h a) b
  rwa [Real.dist_eq] at h'

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T) :
    ∀ᶠ k in atTop, (Ps k).IsCZAtLeast 3 :=
  eventually_isCZAtLeast_three_of_level_tendsto_aux H hH Hs hHs hconv P hcz Ps hPs hPT

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The condition `μ_CZ ≥ 3` is open (Hryniewicz (2014), § 3.3). Let `Hs k → H` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels,
let `P` be a periodic Reeb orbit of `H` of Conley–Zehnder index at least `3`, possibly degenerate, and let `Ps k` be periodic orbits
of `Hs k` with the same image and period. Then `Ps k` has index at least `3` for all large `k`. -/
theorem eventually_isCZAtLeast_three_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (P : ReebOrbit H) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T) :
    ∀ᶠ k in atTop, (Ps k).IsCZAtLeast 3 := by
  first
  | exact _root_.solution H hH Hs hHs hconv P hcz Ps hPs hPT
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
