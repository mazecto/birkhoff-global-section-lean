import Definitions.Def_HryniewiczCriterion_ConleyZehnder
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_disk_openBook_of_isPlaneOpenBook
import Theorems.Thm_FiniteEnergyPlane_exists_planeOpenBook_of_isUnknotted_of_selfLinking
import Theorems.Thm_FiniteEnergyPlane_integral_liouvilleForm_eq
import Theorems.Thm_FiniteEnergyPlane_periodicOrbit_bridge
import Theorems.Thm_FiniteEnergyPlane_isNondegenerate_bridge

section


open HryniewiczCriterion
open scoped ContDiff

private theorem ob_leaf (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (hu : IsUnknotted H P)
    (hsl : HasSelfLinkingNumber H P (-1))
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hnd : (∀ k (R : PeriodicOrbit (Hs k)) (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow (Hs k) R.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0))
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H y)
    (hconv : (∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) Filter.atTop K))
    (hcz : (∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : PeriodicOrbit (Hs k)) (Y : ℝ → (R4 →L[ℝ] R4)),
      IsLinearizedFlow (Hs k) R.x Y → (∫ t in (0 : ℝ)..R.T, liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ czIndexOfPath (linearizedXiPath (Hs k) R Y))) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      ∃ page : ℝ → Plane → R4,
      ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' closedUnitDisk ⊆ energySurface (Hs k)) ∧
      (∀ θ t, page θ (circlePoint t) = Pk.x (Pk.T * t)) ∧
      (∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField (Hs k) (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ energySurface (Hs k), y ∉ Pk.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))) := by
  obtain ⟨K₀, h0⟩ := FiniteEnergyPlane.exists_planeOpenBook_of_isUnknotted_of_selfLinking H hS P hP hu hsl Hs hSk hnd hjet hconv hcz
  obtain ⟨K₁, h1⟩ := hcz (∫ τ in (0 : ℝ)..P.T, FiniteEnergyPlane.liouville (FiniteEnergyPlane.ofR4 (P.x τ)) (deriv (fun s => FiniteEnergyPlane.ofR4 (P.x s)) τ))
  refine ⟨max K₀ K₁, fun k hk Pk hx hT => ?_⟩
  have hPk : Pk.IsPrime := by
    intro t a1 a2
    rw [hx]; exact hP t a1 (hT ▸ a2)
  have hH := (FiniteEnergyPlane.periodicOrbit_bridge (Hs k)).1.2 (hSk k)
  obtain ⟨Q, hQ, hQr, hQT, hbook⟩ := h0 k ((le_max_left _ _).trans hk) Pk hx hT
  have hnd' : ∀ Q' : FiniteEnergyPlane.ReebOrbit (fun y : FiniteEnergyPlane.V 1 => Hs k (fun k => y (Fin.cast (by norm_num) k))), Q'.IsNondegenerate := by
    intro Q'
    obtain ⟨R, hR1, hR2⟩ := ((FiniteEnergyPlane.periodicOrbit_bridge (Hs k)).2 (hSk k)).2 Q'
    exact (FiniteEnergyPlane.isNondegenerate_bridge (Hs k) (hSk k) R Q' hR1.symm hR2).2 (fun Y hY => hnd k R Y hY)
  have hQcz : Q.IsCZAtLeast 3 := by
    intro R' _ hT' Y hY
    refine h1 k ((le_max_right _ _).trans hk) R' Y hY ((FiniteEnergyPlane.integral_liouvilleForm_eq (Hs k) R').le.trans (hT'.symm.le.trans ?_))
    rw [hQT, hx, hT]
  obtain ⟨J, U, hJ, hU⟩ := hbook 1 le_rfl
  exact FiniteEnergyPlane.exists_transverse_disk_openBook_of_isPlaneOpenBook _ hH J hJ Q hQ hQcz (fun Q' _ => hnd' Q') 1 le_rfl U hU Pk hPk hQr

open HryniewiczCriterion

private theorem solution (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (hu : IsUnknotted H P)
    (hsl : HasSelfLinkingNumber H P (-1))
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hnd : (∀ k (R : PeriodicOrbit (Hs k)) (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow (Hs k) R.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0))
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H y)
    (hconv : (∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) Filter.atTop K))
    (hcz : (∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : PeriodicOrbit (Hs k)) (Y : ℝ → (R4 →L[ℝ] R4)),
      IsLinearizedFlow (Hs k) R.x Y → (∫ t in (0 : ℝ)..R.T, liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ czIndexOfPath (linearizedXiPath (Hs k) R Y))) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      ∃ page : ℝ → Plane → R4,
      ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' closedUnitDisk ⊆ energySurface (Hs k)) ∧
      (∀ θ t, page θ (circlePoint t) = Pk.x (Pk.T * t)) ∧
      (∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField (Hs k) (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ energySurface (Hs k), y ∉ Pk.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))) :=
  ob_leaf H hS P hP hu hsl Hs hSk hnd hjet hconv hcz

end

open HryniewiczCriterion
open scoped ContDiff

theorem HryniewiczCriterion.exists_transverse_disk_open_book_of_approx (H : R4 → ℝ) (hS : IsStrictlyStarShapedLevel H)
    (P : PeriodicOrbit H) (hP : P.IsPrime) (hu : IsUnknotted H P)
    (hsl : HasSelfLinkingNumber H P (-1))
    (Hs : ℕ → R4 → ℝ) (hSk : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hnd : (∀ k (R : PeriodicOrbit (Hs k)) (Y : ℝ → (R4 →L[ℝ] R4)), IsLinearizedFlow (Hs k) R.x Y →
      ∀ v : Fin 2 → ℝ, (linearizedXiPath (Hs k) R Y 1).mulVec v = v → v = 0))
    (hjet : ∀ k, ∀ y ∈ P.image, Hs k y = H y ∧ fderiv ℝ (Hs k) y = fderiv ℝ H y)
    (hconv : (∀ m : ℕ, ∀ K : Set R4, IsCompact K →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (Hs k)) (iteratedFDeriv ℝ m H) Filter.atTop K))
    (hcz : (∀ A : ℝ, ∃ K : ℕ, ∀ k, K ≤ k → ∀ (R : PeriodicOrbit (Hs k)) (Y : ℝ → (R4 →L[ℝ] R4)),
      IsLinearizedFlow (Hs k) R.x Y → (∫ t in (0 : ℝ)..R.T, liouvilleForm (R.x t) (deriv R.x t)) ≤ A →
      3 ≤ czIndexOfPath (linearizedXiPath (Hs k) R Y))) :
    ∃ K : ℕ, ∀ k, K ≤ k → ∀ Pk : PeriodicOrbit (Hs k), Pk.x = P.x → Pk.T = P.T →
      ∃ page : ℝ → Plane → R4,
      ContDiff ℝ ∞ (fun z : ℝ × Plane => page z.1 z.2) ∧
      (∀ θ u, page (θ + 1) u = page θ u) ∧
      (∀ θ, IsSmoothDiskEmbedding (page θ)) ∧
      (∀ θ, page θ '' closedUnitDisk ⊆ energySurface (Hs k)) ∧
      (∀ θ t, page θ (circlePoint t) = Pk.x (Pk.T * t)) ∧
      (∀ θ, ∀ u ∈ openUnitDisk,
        hamiltonianVectorField (Hs k) (page θ u) ∉ Set.range (fderiv ℝ (page θ) u)) ∧
      (∀ y ∈ energySurface (Hs k), y ∉ Pk.image →
        ∃! z : ℝ × Plane, z.1 ∈ Set.Ico (0 : ℝ) 1 ∧ z.2 ∈ openUnitDisk ∧ page z.1 z.2 = y) ∧
      (∀ θ : ℝ, ∀ u ∈ openUnitDisk,
        Function.Injective (fderiv ℝ (fun z : ℝ × Plane => page z.1 z.2) (θ, u))) := by
  first
  | exact _root_.solution H hS P hP hu hsl Hs hSk hnd hjet hconv hcz
  | (apply _root_.solution <;> assumption)
