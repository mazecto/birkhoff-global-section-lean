import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Definitions.Def_FiniteEnergyPlane_OpenBook
import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Theorems.Thm_FiniteEnergyPlane_exists_spanningDisk_of_isUnknotted
import Theorems.Thm_FiniteEnergyPlane_exists_spanningDisk_one_nicelyElliptic
import Theorems.Thm_FiniteEnergyPlane_exists_spanningDisk_of_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_specialSpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_isPrime_reebOrbit
import Theorems.Thm_FiniteEnergyPlane_exists_embedded_fastPlane_of_spanningDisk
import Theorems.Thm_FiniteEnergyPlane_integral_liouvilleForm_eq
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_isNondegenerate_bridge
import Theorems.Thm_FiniteEnergyPlane_diskArea_lt_top
import Theorems.Thm_FiniteEnergyPlane_exists_planeOpenBook_of_embedded_fastPlane

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem goal_glue (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hu : HryniewiczCriterion.IsUnknotted H₀ P)
    (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1))
    (Hs : ℕ → HryniewiczCriterion.R4 → ℝ)
    (hSk : ∀ k, HryniewiczCriterion.IsStrictlyStarShapedLevel (Hs k))
    (hnd : ∀ k (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y → ∀ v : Fin 2 → ℝ,
      (HryniewiczCriterion.linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0)
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H₀ y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H₀ y)
    (hconv : ∀ m : ℕ, ∀ K : Set HryniewiczCriterion.R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H₀) atTop K)
    (hcz : ∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y →
      (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ HryniewiczCriterion.czIndexOfPath (HryniewiczCriterion.linearizedXiPath (Hs k) R Y)) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : HryniewiczCriterion.PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      let H : V 1 → ℝ := fun y => Hs k (fun k => y (Fin.cast (by norm_num) k))
      ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (Pk.x τ)) ∧
        Q.T = ∫ τ in (0 : ℝ)..Pk.T, liouville (ofR4 (Pk.x τ)) (deriv (fun s => ofR4 (Pk.x s)) τ) ∧
        (∀ R : ReebOrbit H, R.T ≤ Q.T → R.IsNondegenerate ∧ R.IsCZAtLeast 3) ∧
        ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
          IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf Q 1 ∧ IsEmbeddedPlane u₀ := by
  obtain ⟨e, ρ, he⟩ := exists_spanningDisk_of_isUnknotted H₀ hH₀ P hu
  obtain ⟨e, ρ, z₀, he, hz₀⟩ := exists_spanningDisk_one_nicelyElliptic H₀ hH₀ P hP hsl e ρ he
  have hρ : 1 < ρ := he.1.2.1
  have hH := (periodicOrbit_bridge H₀).1.2 hH₀
  have hHk := fun k => (periodicOrbit_bridge (Hs k)).1.2 (hSk k)
  obtain ⟨ek, hek, harea⟩ := exists_spanningDisk_of_tendsto
    (fun y => H₀ (fun k => y (Fin.cast (by norm_num) k))) hH
    (fun k y => Hs k (fun k => y (Fin.cast (by norm_num) k))) hHk hconv _
    (by
      rintro k y ⟨τ, rfl⟩
      exact ((hjet k (P.x τ) ⟨τ, rfl⟩).1).trans (P.trajectory.2 τ))
    e ρ he z₀ hz₀ ((1 + ρ) / 2) (by linarith) (by linarith) 1 one_pos
  set a : ℝ := ∫ τ in (0 : ℝ)..P.T, liouville (ofR4 (P.x τ)) (deriv (fun s => ofR4 (P.x s)) τ) with ha
  set C : ℝ := max ((diskArea e).toReal + 2) (a + 1) with hCdef
  obtain ⟨K₁, hK₁⟩ := hcz C
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 harea
  refine ⟨max K₁ K₂, fun k hk Pk hx hT => ?_⟩
  intro H
  have hPk : Pk.IsPrime := by
    intro t h0 h1
    rw [hx]
    exact hP t h0 (hT ▸ h1)
  have hndk : ∀ Q : ReebOrbit H, Q.IsNondegenerate := by
    intro Q
    obtain ⟨R, hR1, hR2⟩ := ((periodicOrbit_bridge (Hs k)).2 (hSk k)).2 Q
    exact (isNondegenerate_bridge (Hs k) (hSk k) R Q hR1.symm hR2).2 (fun Y hY => hnd k R Y hY)
  have hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3 := by
    intro Q hQ
    refine ⟨hndk Q, ?_⟩
    intro R' _ hT' Y hY
    exact hK₁ k ((le_max_left _ _).trans hk) R' Y hY
      ((integral_liouvilleForm_eq (Hs k) R').le.trans (hT'.symm.le.trans hQ))
  obtain ⟨Q, hQp, hQr, hQT⟩ := exists_isPrime_reebOrbit (Hs k) (hSk k) Pk hPk
  have hQa : Q.T = a := by rw [hQT, hx, hT]
  have hQC : Q.T ≤ C := by rw [hQa]; exact le_trans (by linarith) (le_max_right _ _)
  have hcirc : IsSpanningDisk H (Set.range Q.x) (ek k) ((1 + ρ) / 2) := by
    rw [hQr, hx]
    exact (hek k).1
  have hCk : diskArea (ek k) < ENNReal.ofReal C := by
    refine (hK₂ k ((le_max_right _ _).trans hk)).trans_le ?_
    have hfin := (diskArea_lt_top e (he.1.1.of_le (by simp))).ne
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one]
    exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_max_left _ _))
  obtain ⟨e', z₁, hs, hsC⟩ := exists_specialSpanningDisk H (hHk k) Q hQp C hndk (hQ Q hQC).2 (ek k) _ hcirc z₀
    (hek k).2 hCk
  exact ⟨Q, hQp, hQr, hQT, fun R hR => hQ R (hR.trans hQC),
    exists_embedded_fastPlane_of_spanningDisk H (hHk k) Q hQp e' z₁ hs C hsC hQ⟩

private theorem exists_planeOpenBook_of_isUnknotted_of_selfLinking_aux (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hu : HryniewiczCriterion.IsUnknotted H₀ P)
    (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1))
    (Hs : ℕ → HryniewiczCriterion.R4 → ℝ)
    (hSk : ∀ k, HryniewiczCriterion.IsStrictlyStarShapedLevel (Hs k))
    (hnd : ∀ k (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y → ∀ v : Fin 2 → ℝ,
      (HryniewiczCriterion.linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0)
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H₀ y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H₀ y)
    (hconv : ∀ m : ℕ, ∀ K : Set HryniewiczCriterion.R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H₀) atTop K)
    (hcz : ∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y →
      (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ HryniewiczCriterion.czIndexOfPath (HryniewiczCriterion.linearizedXiPath (Hs k) R Y)) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : HryniewiczCriterion.PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      let H : V 1 → ℝ := fun y => Hs k (fun k => y (Fin.cast (by norm_num) k))
      ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (Pk.x τ)) ∧
        Q.T = ∫ τ in (0 : ℝ)..Pk.T, liouville (ofR4 (Pk.x τ)) (deriv (fun s => ofR4 (Pk.x s)) τ) ∧
        ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
          IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J Q l U := by
  obtain ⟨K, hK⟩ := goal_glue H₀ hH₀ P hP hu hsl Hs hSk hnd hjet hconv hcz
  refine ⟨K, fun k hk Pk hx hT => ?_⟩
  obtain ⟨Q, h1, h2, h3, h5, h4⟩ := hK k hk Pk hx hT
  exact ⟨Q, h1, h2, h3, exists_planeOpenBook_of_embedded_fastPlane (Hs k) (hSk k) Q h5 h4⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hu : HryniewiczCriterion.IsUnknotted H₀ P)
    (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1))
    (Hs : ℕ → HryniewiczCriterion.R4 → ℝ)
    (hSk : ∀ k, HryniewiczCriterion.IsStrictlyStarShapedLevel (Hs k))
    (hnd : ∀ k (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y → ∀ v : Fin 2 → ℝ,
      (HryniewiczCriterion.linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0)
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H₀ y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H₀ y)
    (hconv : ∀ m : ℕ, ∀ K : Set HryniewiczCriterion.R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H₀) atTop K)
    (hcz : ∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y →
      (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ HryniewiczCriterion.czIndexOfPath (HryniewiczCriterion.linearizedXiPath (Hs k) R Y)) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : HryniewiczCriterion.PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      let H : V 1 → ℝ := fun y => Hs k (fun k => y (Fin.cast (by norm_num) k))
      ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (Pk.x τ)) ∧
        Q.T = ∫ τ in (0 : ℝ)..Pk.T, liouville (ofR4 (Pk.x τ)) (deriv (fun s => ofR4 (Pk.x s)) τ) ∧
        ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
          IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J Q l U :=
  FiniteEnergyPlane.exists_planeOpenBook_of_isUnknotted_of_selfLinking_aux H₀ hH₀ P hP hu hsl Hs hSk hnd hjet hconv hcz

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hryniewicz (2014), Theorem 3.4; Hryniewicz (2012), Theorem 2.5. Let `P` be a prime unknotted
periodic orbit of self-linking number `-1` on a strictly star-shaped level of `H₀`, and let `Hs k → H₀` in `C^∞_loc`, with strictly
star-shaped nondegenerate levels, agree with `H₀` to first order along `P`. Suppose that for every `A` all periodic
orbits of `Hs k` of action at most `A` have Conley–Zehnder index at least `3` when `k` is large. Then for all large `k` the orbit
`P` of `Hs k` is, in `V 1`, the image of a prime periodic Reeb orbit `Q` whose period is the action of `P`, and for every
`l ≥ 1` the level of `Hs k` has, for some compatible `J`, a `C^l` open book decomposition with binding `Q` whose pages are the projections of
embedded fast finite-energy `J̃`-holomorphic planes asymptotic to `Q`. -/
theorem exists_planeOpenBook_of_isUnknotted_of_selfLinking (H₀ : HryniewiczCriterion.R4 → ℝ)
    (hH₀ : HryniewiczCriterion.IsStrictlyStarShapedLevel H₀) (P : HryniewiczCriterion.PeriodicOrbit H₀)
    (hP : P.IsPrime) (hu : HryniewiczCriterion.IsUnknotted H₀ P)
    (hsl : HryniewiczCriterion.HasSelfLinkingNumber H₀ P (-1))
    (Hs : ℕ → HryniewiczCriterion.R4 → ℝ)
    (hSk : ∀ k, HryniewiczCriterion.IsStrictlyStarShapedLevel (Hs k))
    (hnd : ∀ k (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y → ∀ v : Fin 2 → ℝ,
      (HryniewiczCriterion.linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0)
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H₀ y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H₀ y)
    (hconv : ∀ m : ℕ, ∀ K : Set HryniewiczCriterion.R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H₀) atTop K)
    (hcz : ∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : HryniewiczCriterion.PeriodicOrbit (Hs k))
      (Y : ℝ → (HryniewiczCriterion.R4 →L[ℝ] HryniewiczCriterion.R4)),
      HryniewiczCriterion.IsLinearizedFlow (Hs k) R.x Y →
      (∫ t in (0 : ℝ)..R.T, HryniewiczCriterion.liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ HryniewiczCriterion.czIndexOfPath (HryniewiczCriterion.linearizedXiPath (Hs k) R Y)) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : HryniewiczCriterion.PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      let H : V 1 → ℝ := fun y => Hs k (fun k => y (Fin.cast (by norm_num) k))
      ∃ Q : ReebOrbit H, Q.IsPrime ∧ Set.range Q.x = Set.range (fun τ => ofR4 (Pk.x τ)) ∧
        Q.T = ∫ τ in (0 : ℝ)..Pk.T, liouville (ofR4 (Pk.x τ)) (deriv (fun s => ofR4 (Pk.x s)) τ) ∧
        ∀ l : ℕ, 1 ≤ l → ∃ (J : V 1 → V 1 →L[ℝ] V 1) (U : ℝ × ℂ → V 1),
          IsCompatibleXiStructure H J ∧ IsPlaneOpenBook H J Q l U := by
  first
  | exact _root_.solution H₀ hH₀ P hP hu hsl Hs hSk hnd hjet hconv hcz
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
