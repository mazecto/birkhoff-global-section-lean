import Mathlib
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Theorems.Thm_JHolomorphic_tendsto_fderiv_of_tendstoCInftyLocOn

section




namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff

private theorem ac_clm (L : R4 →L[ℝ] ℝ) (v : R4) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) + v 2 * L (Pi.single 2 1) + v 3 * L (Pi.single 3 1) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_smul, Fin.sum_univ_four, smul_eq_mul]

private theorem ac_liouville (H : R4 → ℝ) (x : R4) :
    liouvilleForm x (hamiltonianVectorField H x) = fderiv ℝ H x x / 2 := by
  rw [ac_clm (fderiv ℝ H x) x]
  simp [liouvilleForm, hamiltonianVectorField, partialDeriv] <;> ring

private theorem ac_bdd {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ s ∈ K, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 s) (𝓝 (g s))) :
    ∃ M : ℝ, ∀ᶠ k in atTop, ∀ s ∈ K, |f k s| ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M : ℝ, ∀ᶠ k in atTop, ∀ s ∈ S, |f k s| ≤ M) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S S' hS ⟨M, hM⟩
    exact ⟨M, hM.mono fun k hk s hs => hk s (hS hs)⟩
  · rintro S S' ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨max M M', ?_⟩
    filter_upwards [hM, hM'] with k h1 h2 s hs
    rcases hs with hs | hs
    · exact (h1 s hs).trans (le_max_left _ _)
    · exact (h2 s hs).trans (le_max_right _ _)
  · intro s hs
    have h1 := ((h s hs).abs).eventually (gt_mem_nhds (lt_add_one |g s|))
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h1
    exact ⟨{x | pb x}, mem_nhdsWithin_of_mem_nhds hpb, |g s| + 1, hpa.mono fun k hk x hx => (hp hk hx).le⟩

private theorem tendsto_action_of_tendsto_periodicOrbit_aux (H : R4 → ℝ) (hH : ContDiff ℝ ∞ H)
    (Hs : ℕ → R4 → ℝ) (hHs : ∀ k, ContDiff ℝ ∞ (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..P.T, liouvilleForm (P.x t) (deriv P.x t))) := by
  have hc : JHolomorphic.TendstoCInftyLocOn Hs H univ := fun K _ hK m => hconv m K hK
  have e : ∀ (G : R4 → ℝ) (Q : PeriodicOrbit G), (∫ t in (0 : ℝ)..Q.T, liouvilleForm (Q.x t) (deriv Q.x t)) =
      Q.T * ∫ s in (0 : ℝ)..1, fderiv ℝ G (Q.x (Q.T * s)) (Q.x (Q.T * s)) / 2 := by
    intro G Q
    have h1 : ∀ t, liouvilleForm (Q.x t) (deriv Q.x t) = fderiv ℝ G (Q.x t) (Q.x t) / 2 := fun t => by
      rw [(Q.trajectory.1 t).deriv, ac_liouville]
    simp only [h1]
    rw [intervalIntegral.mul_integral_comp_mul_left (f := fun t => fderiv ℝ G (Q.x t) (Q.x t) / 2)]
    simp
  have hcx : ∀ (G : R4 → ℝ) (Q : PeriodicOrbit G), Continuous Q.x := fun G Q =>
    continuous_iff_continuousAt.2 fun t => (Q.trajectory.1 t).continuousAt
  have hcF : ∀ (G : R4 → ℝ), ContDiff ℝ ∞ G → ∀ Q : PeriodicOrbit G,
      Continuous fun s : ℝ => fderiv ℝ G (Q.x (Q.T * s)) (Q.x (Q.T * s)) / 2 := fun G hG Q => by
    have h1 : Continuous fun s : ℝ => Q.x (Q.T * s) := (hcx G Q).comp (continuous_const.mul continuous_id)
    exact (((hG.continuous_fderiv (by simp)).comp h1).clm_apply h1).div_const 2
  have hj : ∀ s : ℝ, Tendsto (fun p : ℕ × ℝ => fderiv ℝ (Hs p.1) ((R p.1).x ((R p.1).T * p.2)) ((R p.1).x ((R p.1).T * p.2)) / 2)
      (atTop ×ˢ 𝓝 s) (𝓝 (fderiv ℝ H (P.x (P.T * s)) (P.x (P.T * s)) / 2)) := by
    intro s
    have h1 : Tendsto (fun p : ℕ × ℝ => (R p.1).T * p.2) (atTop ×ˢ 𝓝 s) (𝓝 (P.T * s)) :=
      (hT.comp tendsto_fst).mul tendsto_snd
    have h2 : Tendsto (fun p : ℕ × ℝ => (R p.1).x ((R p.1).T * p.2)) (atTop ×ˢ 𝓝 s) (𝓝 (P.x (P.T * s))) := by
      refine tendsto_comp_of_locally_uniform_limit (F := fun p : ℕ × ℝ => (R p.1).x) (f := P.x)
        (hcx H P).continuousAt h1 ?_
      intro u hu
      obtain ⟨S, hS, he⟩ := hx u hu (P.T * s)
      exact ⟨S, hS, tendsto_fst.eventually he⟩
    have h3 := (JHolomorphic.tendsto_fderiv_of_tendstoCInftyLocOn isOpen_univ Hs H hH.contDiffOn hc
      (atTop ×ˢ 𝓝 s) Prod.fst tendsto_fst _ _ (mem_univ _) h2).2
    have h4 : Tendsto (fun p : ℕ × ℝ => fderiv ℝ (Hs p.1) ((R p.1).x ((R p.1).T * p.2)) ((R p.1).x ((R p.1).T * p.2)))
        (atTop ×ˢ 𝓝 s) (𝓝 (fderiv ℝ H (P.x (P.T * s)) (P.x (P.T * s)))) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := R4) (F := ℝ)).continuous.tendsto
        (fderiv ℝ H (P.x (P.T * s)), P.x (P.T * s))).comp (h3.prodMk_nhds h2)
    exact h4.div_const 2
  obtain ⟨M, hM⟩ := ac_bdd
    (f := fun k s => fderiv ℝ (Hs k) ((R k).x ((R k).T * s)) ((R k).x ((R k).T * s)) / 2)
    (g := fun s => fderiv ℝ H (P.x (P.T * s)) (P.x (P.T * s)) / 2)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s _ => hj s
  simp only [e]
  refine hT.mul ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun k => (hcF _ (hHs k) (R k)).aestronglyMeasurable
  · filter_upwards [hM] with k hk
    refine Eventually.of_forall fun t ht => hk t ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · refine Eventually.of_forall fun t _ => ?_
    exact (hj t).comp (tendsto_id.prodMk tendsto_const_nhds)

end HryniewiczCriterion

open HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

private theorem solution (H : R4 → ℝ) (hH : ContDiff ℝ ∞ H)
    (Hs : ℕ → R4 → ℝ) (hHs : ∀ k, ContDiff ℝ ∞ (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..P.T, liouvilleForm (P.x t) (deriv P.x t))) :=
  tendsto_action_of_tendsto_periodicOrbit_aux H hH Hs hHs hconv P R hT hx

end

namespace HryniewiczCriterion

open Filter Topology Set
open scoped ContDiff Real

/-- The actions of periodic orbits converge when the Hamiltonians converge in `C^∞_loc`, the periods converge, and the orbits converge
locally uniformly. -/
theorem tendsto_action_of_tendsto_periodicOrbit (H : R4 → ℝ) (hH : ContDiff ℝ ∞ H)
    (Hs : ℕ → R4 → ℝ) (hHs : ∀ k, ContDiff ℝ ∞ (Hs k))
    (hconv : ∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) atTop K)
    (P : PeriodicOrbit H) (R : ∀ k, PeriodicOrbit (Hs k))
    (hT : Tendsto (fun k => (R k).T) atTop (𝓝 P.T))
    (hx : TendstoLocallyUniformly (fun k => (R k).x) P.x atTop) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..(R k).T, liouvilleForm ((R k).x t) (deriv (R k).x t)) atTop
      (𝓝 (∫ t in (0 : ℝ)..P.T, liouvilleForm (P.x t) (deriv P.x t))) := by
  first
  | exact _root_.solution H hH Hs hHs hconv P R hT hx
  | (apply _root_.solution <;> assumption)

end HryniewiczCriterion
