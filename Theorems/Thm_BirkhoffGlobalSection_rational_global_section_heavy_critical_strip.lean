import Definitions.Def_BirkhoffGlobalSection
import Mathlib
import Definitions.Def_BirkhoffGlobalSection_TangentialHessian
import Theorems.Thm_SmoothAnalysis_exists_contDiffAt_ray_scale
import Theorems.Thm_SmoothAnalysis_contDiff_of_autonomous_ode
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree
import Theorems.Thm_BirkhoffGlobalSection_left_component_ray_exists
import Theorems.Thm_BirkhoffGlobalSection_left_component_ray_unique_scale
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_compact
import Theorems.Thm_BirkhoffGlobalSection_exists_turning_coordinate_heavy_critical_strip
import Theorems.Thm_CurveTheory_exists_positive_real_times
import Theorems.Thm_BirkhoffGlobalSection_exists_uniform_turning_rate
import Theorems.Thm_BirkhoffGlobalSection_exists_embedded_page_of_homogeneous_coordinate
import Definitions.Def_BirkhoffGlobalSection_LiftedRationalPage
import Theorems.Thm_BirkhoffGlobalSection_lifted_rational_page_descends
import Theorems.Thm_BirkhoffGlobalSection_antipodal_symmetry
import Theorems.Thm_BirkhoffGlobalSection_antipodal_trajectory_double_lift_is_double_cover

section




namespace BirkhoffGlobalSection.LaunchBound
set_option autoImplicit false

-- part KOL_field
section
open Set
open TangentialHessian

/-- position as a complex number -/
private def zc (s : Phase) : ℂ := ⟨s 0, s 1⟩

end

-- part KOC_inv
section
open Set Filter Topology
open scoped ContDiff
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem exists_smooth_scale {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∉ K) {H : E → ℝ} (hH : ∀ s ∈ K, ContDiffAt ℝ ∞ H s)
    (hz : ∀ s ∈ K, H s = 0) (hr : ∀ s ∈ K, fderiv ℝ H s s ≠ 0) (hex : ∀ y : E, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ r • y ∈ K)
    (huniq : ∀ (y : E) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t) :
    ∃ l : E → ℝ, (∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y) ∧ ∀ s ∈ K, l s = 1 :=
  SmoothAnalysis.exists_contDiffAt_ray_scale hK h0 hH hz hr hex huniq

private theorem contDiff_of_ode {V : E → E} {s : ℝ → E} (hs : ∀ t, HasDerivAt s (V (s t)) t) (hV : ∀ t, ContDiffAt ℝ ∞ V (s t)) :
    ContDiff ℝ ∞ s := SmoothAnalysis.contDiff_of_autonomous_ode hs hV

end

-- part KOC_wg
section
open Set Filter Topology Real
open scoped ContDiff

private theorem zc_zero : zc 0 = 0 := by apply Complex.ext <;> simp [zc]
section
variable {μ a : ℝ} {χ : ℝ → ℝ} {N : ℂ × ℂ → ℂ} {P : ℂ → ℂ}
end

end

-- part KOL_orbit
section
open Set Real

private theorem flow_deriv {μ c : ℝ} {φ : Flow ℝ (LeftEnergyState μ c)}
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (x : LeftEnergyState μ c) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((φ t x : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField (leviCivitaHamiltonian μ c) (φ t x : LeftEnergyState μ c)) t := by
  have h : HasDerivAt (fun u : ℝ => ((φ u (φ t x) : LeftEnergyState μ c) : Phase))
      (hamiltonianVectorField (leviCivitaHamiltonian μ c) (φ t x : LeftEnergyState μ c)) (t - t) := by
    rw [sub_self]; exact hφ (φ t x)
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show _ = ((φ (s - t) (φ t x) : LeftEnergyState μ c) : Phase)
  rw [← φ.map_add, sub_add_cancel]

end

-- part KOC_orbit
section
open Set Filter Topology Real
open scoped ContDiff

private theorem contDiffAt_field {μ c : ℝ} {s : Phase} (hD : 0 < secondCollisionDistanceSq s) :
    ContDiffAt ℝ ∞ (hamiltonianVectorField (leviCivitaHamiltonian μ c)) s := by
  have h := leviCivita_smoothAt_of_secondCollisionFree μ c s hD
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun s => partialDerivative (leviCivitaHamiltonian μ c) s i) s := fun i => by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (leviCivitaHamiltonian μ c)) s := h.fderiv_right (by simp)
    exact h1.clm_apply contDiffAt_const
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact hp 2
  · exact hp 3
  · exact (hp 0).neg
  · exact (hp 1).neg

end

-- part KOC_main
section
open Set Filter Topology Real
open scoped ContDiff
section rays
variable {μ c : ℝ}

private theorem zero_notMem (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) : (0 : Phase) ∉ leftEnergyComponent μ c := fun h => by
  have := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc 0 h
  rw [map_zero] at this; exact lt_irrefl _ this

/-- every nonzero vector is a positive multiple of a unit vector -/
private theorem exists_unit {y : Phase} (hy : y ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∃ x ∈ unitThreeSphere, y = m • x := by
  have h0 : 0 < ∑ i, y i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by have : y i ≠ 0 := hi; positivity⟩
  have hm := Real.sqrt_pos.2 h0
  refine ⟨√(∑ i, y i ^ 2), hm, (√(∑ i, y i ^ 2))⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]⟩
  have e : ∀ s : Phase, zNormSq s + wNormSq s = ∑ i, s i ^ 2 := fun s => by simp only [zNormSq, wNormSq, Fin.sum_univ_four]; ring
  refine (e _).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

private theorem ray_exists (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) (y : Phase) (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r • y ∈ leftEnergyComponent μ c := by
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_unit hy
  obtain ⟨r, hr, h⟩ := left_component_ray_exists μ c hμ0 hμ1 hc x hx
  refine ⟨r / m, by positivity, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ hm.ne']; exact h

private theorem ray_unique (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) (y : Phase) (r t : ℝ) (hy : y ≠ 0) (hr : 0 < r) (ht : 0 < t)
    (h1 : r • y ∈ leftEnergyComponent μ c) (h2 : t • y ∈ leftEnergyComponent μ c) : r = t := by
  obtain ⟨m, hm, x, hx, rfl⟩ := exists_unit hy
  rw [smul_smul] at h1 h2
  exact mul_right_cancel₀ hm.ne' (left_component_ray_unique_scale μ c hμ0 hμ1 hc x hx _ _ (mul_pos hr hm) (mul_pos ht hm) h1 h2)

/-- **Smooth rays onto the energy component.** -/
private theorem exists_component_scale (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : belowFirstCriticalValue μ c) :
    ∃ l : Phase → ℝ, (∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ leftEnergyComponent μ c ∧ ContDiffAt ℝ ∞ l y) ∧ ∀ s ∈ leftEnergyComponent μ c, l s = 1 := by
  have hreg : ∀ s ∈ leftEnergyComponent μ c, s ∈ regularEnergyLocus μ c := fun s hs => connectedComponentIn_subset _ _ hs
  exact exists_smooth_scale (left_energy_component_compact μ c hμ0 hμ1 hc) (zero_notMem hμ0 hμ1 hc)
    (fun s hs => leviCivita_smoothAt_of_secondCollisionFree μ c s (hreg s hs).2) (fun s hs => (hreg s hs).1)
    (fun s hs => (left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc s hs).ne') (ray_exists hμ0 hμ1 hc) (ray_unique hμ0 hμ1 hc)
end rays

private theorem exists_glued_coordinate {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ (δ : AntipodalPeriodicTrajectory φ) (a : ℝ) (W : Phase → ℂ) (S : ℂ × ℂ → Phase), IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧ 0 < a ∧
      (∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) ∧ (∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q) ∧
      (∀ q, zc (S q) = q.1 ∧ W (S q) = q.2) ∧ (∀ s, S (zc s, W s) = s) ∧
      (∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) ∧ (∀ s, W (-s) = -W s) ∧
      (∀ s ∈ leftEnergyComponent μ c, W s = 0 ↔ ∃ t, ((φ t δ.point : LeftEnergyState μ c) : Phase) = s) ∧
      ∀ (s : ℝ → Phase) (t : ℝ), HasDerivAt s (hamiltonianVectorField (leviCivitaHamiltonian μ c) (s t)) t → s t ∈ leftEnergyComponent μ c →
        ∃ W', HasDerivAt (fun t => W (s t)) W' t ∧ (W (s t) ≠ 0 → (starRingEnd ℂ (W (s t)) * W').im < 0) ∧
          (zc (s t) ≠ 0 → ‖W (s t)‖ ≤ 2 / 5 * (a * ‖zc (s t)‖) → (starRingEnd ℂ (W (s t)) * W').im ≤ -(a / 10 * ‖W (s t)‖ ^ 2)) :=
  exists_turning_coordinate_heavy_critical_strip hμ0 hμ hc hc2 φ hφ hanti

end

-- part KOD_turn
section
open Set Filter Topology Real
open scoped ContDiff

private theorem returns_of_turning {w w' : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hd : ∀ t, HasDerivAt w (w' t) t) (h0 : ∀ t, w t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ t, (starRingEnd ℂ (w t) * w' t).im ≤ -(ε * ‖w t‖ ^ 2)) (R : ℝ) :
    (∃ t, R < t ∧ ∃ r : ℝ, 0 < r ∧ w t = r) ∧ ∃ t, t < R ∧ ∃ r : ℝ, 0 < r ∧ w t = r := CurveTheory.exists_positive_real_times hw hd h0 hε hr R

private theorem exists_uniform_rate {K : Set Phase} (hK : IsCompact K) (h0 : (0 : Phase) ∉ K) {W : Phase → ℂ} {V : Phase → Phase} {a : ℝ} (ha : 0 < a)
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hV : ∀ s ∈ K, ContinuousAt V s) (hz0 : ∀ s, zc s = 0 → W s = 0 → s = 0)
    (neg : ∀ s ∈ K, W s ≠ 0 → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im < 0)
    (near : ∀ s ∈ K, zc s ≠ 0 → ‖W s‖ ≤ 2 / 5 * (a * ‖zc s‖) → (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(a / 10 * ‖W s‖ ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, (starRingEnd ℂ (W s) * fderiv ℝ W s (V s)).im ≤ -(ε * ‖W s‖ ^ 2) :=
  exists_uniform_turning_rate hK h0 ha hW hV hz0 neg near

end

-- part PUB_page
section
open Set
open scoped ContDiff

private theorem pub_page {K : Set Phase} {W : Phase → ℂ} {S : ℂ × ℂ → Phase} {l : Phase → ℝ}
    (hW : ∀ s, s ≠ 0 → ContDiffAt ℝ ∞ W s) (hS : ∀ q, q ≠ 0 → ContDiffAt ℝ ∞ S q)
    (hSW : ∀ q, (⟨S q 0, S q 1⟩ : ℂ) = q.1 ∧ W (S q) = q.2) (hWS : ∀ s, S (⟨s 0, s 1⟩, W s) = s)
    (hom : ∀ r : ℝ, 0 < r → ∀ s, W (r • s) = r * W s) (odd : ∀ s, W (-s) = -W s)
    (hl : ∀ y, y ≠ 0 → 0 < l y ∧ l y • y ∈ K ∧ ContDiffAt ℝ ∞ l y)
    (uniq : ∀ (y : Phase) (r t : ℝ), y ≠ 0 → 0 < r → 0 < t → r • y ∈ K → t • y ∈ K → r = t)
    (h0 : (0 : Phase) ∉ K) (hsym : ∀ s ∈ K, -s ∈ K) :
    ∃ page : Plane → Phase, (∀ u, page u ∈ K) ∧ (∀ u, ContDiffAt ℝ ∞ page u) ∧ Function.Injective page ∧
      (∀ u, Function.Injective (fderiv ℝ page u)) ∧ page '' unitCircle = {s ∈ K | W s = 0} ∧
      (∀ u ∈ closedUnitDisk, ∀ v ∈ closedUnitDisk, (page u = -page v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u)) ∧
      (∀ u ∈ openUnitDisk, ∃ r : ℝ, 0 < r ∧ W (page u) = r) ∧
      (∀ s ∈ K, ∀ r : ℝ, 0 < r → W s = r → ∃ u ∈ openUnitDisk, s = page u) ∧
      ∀ (u : Plane) (V : Phase), (starRingEnd ℂ (W (page u)) * fderiv ℝ W (page u) V).im < 0 → V ∉ Set.range (fderiv ℝ page u) :=
  exists_embedded_page_of_homogeneous_coordinate hW hS hSW hWS hom odd hl uniq h0 hsym

end

-- part KOD_main
section
open Set Filter Topology Real
open scoped ContDiff

/-- **The section in the heavy critical strip.** -/
private theorem exists_section_heavy_strip {μ c : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) := by
  have hμ1 : μ < 1 := by linarith
  obtain ⟨-, hinv, hfree⟩ := antipodal_symmetry μ c hμ0 hμ1 hc
  obtain ⟨δ, a, W, S, hδ, ha, Ws, Ss, hS, SW, hom, odd, zeros, turn⟩ := exists_glued_coordinate hμ0 hμ hc hc2 φ hφ hanti
  obtain ⟨l, hl, -⟩ := exists_component_scale hμ0 hμ1 hc
  have h0 := zero_notMem hμ0 hμ1 hc
  have hreg : ∀ s ∈ leftEnergyComponent μ c, s ∈ regularEnergyLocus μ c := fun s hs => connectedComponentIn_subset _ _ hs
  obtain ⟨page, D1, D2, D3, D4, D5, D6, D7, D8, D9⟩ := pub_page Ws Ss hS SW hom odd hl (ray_unique hμ0 hμ1 hc) h0 fun s hs => (hinv s).1 hs
  have W0 : W 0 = 0 := by have := odd 0; rw [neg_zero] at this; exact self_eq_neg.1 this
  have ne : ∀ s ∈ leftEnergyComponent μ c, s ≠ 0 := fun s hs h => h0 (h ▸ hs)
  -- the turning rate as a function on the component
  have dW : ∀ (p : LeftEnergyState μ c) (t : ℝ), HasDerivAt (fun t => W ((φ t p : LeftEnergyState μ c) : Phase))
      (fderiv ℝ W ((φ t p : LeftEnergyState μ c) : Phase) (hamiltonianVectorField (leviCivitaHamiltonian μ c) ((φ t p : LeftEnergyState μ c) : Phase))) t :=
    fun p t => (((Ws _ (ne _ (φ t p).2)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t (flow_deriv hφ p t)
  have key : ∀ s ∈ leftEnergyComponent μ c,
      (W s ≠ 0 → (starRingEnd ℂ (W s) * fderiv ℝ W s (hamiltonianVectorField (leviCivitaHamiltonian μ c) s)).im < 0) ∧
      (zc s ≠ 0 → ‖W s‖ ≤ 2 / 5 * (a * ‖zc s‖) →
        (starRingEnd ℂ (W s) * fderiv ℝ W s (hamiltonianVectorField (leviCivitaHamiltonian μ c) s)).im ≤ -(a / 10 * ‖W s‖ ^ 2)) := by
    intro s hs
    have e0 : ((φ 0 ⟨s, hs⟩ : LeftEnergyState μ c) : Phase) = s := by rw [φ.map_zero_apply]
    obtain ⟨W', h1, h2, h3⟩ := turn (fun t => ((φ t ⟨s, hs⟩ : LeftEnergyState μ c) : Phase)) 0 (flow_deriv hφ ⟨s, hs⟩ 0) (φ 0 ⟨s, hs⟩).2
    rw [h1.unique (dW ⟨s, hs⟩ 0)] at h2 h3
    simp only [e0] at h2 h3
    exact ⟨h2, h3⟩
  obtain ⟨ε, hε, rate⟩ := exists_uniform_rate (left_energy_component_compact μ c hμ0 hμ1 hc) h0 ha Ws
    (fun s hs => (contDiffAt_field (hreg s hs).2).continuousAt) (fun s h1 h2 => by rw [← SW s, h1, h2, ← SW 0, zc_zero, W0])
    (fun s hs => (key s hs).1) (fun s hs => (key s hs).2)
  have horb : orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) = {s ∈ leftEnergyComponent μ c | W s = 0} := by
    ext s; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(φ t _).2, (zeros _ (φ t _).2).2 ⟨t, rfl⟩⟩
    · rintro ⟨hs, h⟩
      obtain ⟨t, ht⟩ := (zeros s hs).1 h
      exact ⟨t, ht⟩
  refine ⟨δ, hδ, lifted_rational_page_descends φ hanti hinv hfree _ (antipodal_trajectory_double_lift_is_double_cover φ hanti hfree δ)
    { page := page
      mapsTo := fun u _ => D1 u
      smooth := fun u _ => D2 u
      injective := fun u _ v _ h => D3 h
      immersion := fun u _ => D4 u
      transverse := fun u hu => D9 u _ ((key _ (D1 u)).1 ?_)
      boundary := by rw [horb]; exact D5
      antipodal_fibers := D6
      returns := fun s hs => ?_ }⟩
  · obtain ⟨r, hr, h⟩ := D7 u hu
    rw [h]; exact_mod_cast hr.ne'
  · have hne : ∀ t, W ((φ t s : LeftEnergyState μ c) : Phase) ≠ 0 := fun t h => hs (by
      obtain ⟨τ, hτ⟩ := (zeros _ (φ t s).2).1 h
      refine ⟨-t + τ, ?_⟩
      have h1 : φ τ δ.point = φ t s := Subtype.ext hτ
      show ((φ (-t + τ) δ.point : LeftEnergyState μ c) : Phase) = s
      rw [φ.map_add, h1, ← φ.map_add, neg_add_cancel, φ.map_zero_apply])
    have ss : ContDiff ℝ ∞ fun t => ((φ t s : LeftEnergyState μ c) : Phase) :=
      contDiff_of_ode (flow_deriv hφ s) fun t => contDiffAt_field (hreg _ (φ t s).2).2
    have sw : ContDiff ℝ ∞ fun t => W ((φ t s : LeftEnergyState μ c) : Phase) :=
      contDiff_iff_contDiffAt.2 fun t => (Ws _ (ne _ (φ t s).2)).comp t ss.contDiffAt
    have ret := returns_of_turning sw (dW s) hne hε fun t => rate _ (φ t s).2
    refine ⟨fun R => ?_, fun R => ?_⟩
    · obtain ⟨t, ht, r, hr, h⟩ := (ret R).1
      obtain ⟨u, hu, h1⟩ := D8 _ (φ t s).2 r hr h
      exact ⟨t, ht, u, hu, Or.inl h1⟩
    · obtain ⟨t, ht, r, hr, h⟩ := (ret R).2
      obtain ⟨u, hu, h1⟩ := D8 _ (φ t s).2 r hr h
      exact ⟨t, ht, u, hu, Or.inl h1⟩

end

end BirkhoffGlobalSection.LaunchBound

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) :=
  BirkhoffGlobalSection.LaunchBound.exists_section_heavy_strip hμ0 hμ hc hc2 φ hφ hanti

end

namespace BirkhoffGlobalSection

/-- Around the primary of mass `1 - μ ≥ 1/2`, at every subcritical energy less than `1/50` from the critical one, some geometric retrograde
trajectory has a double lift that bounds a rational disk-like global surface of section. -/
theorem rational_global_section_heavy_critical_strip (μ c : ℝ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (hc : belowFirstCriticalValue μ c)
    (hc2 : c < 1 / 50 - firstCriticalValue μ) (φ : Flow ℝ (LeftEnergyState μ c)) (hφ : IsLeviCivitaHamiltonianFlow μ c φ)
    (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      RationalDiskLikeGlobalSurfaceOfSection φ hanti (antipodalTrajectoryDoubleLift φ hanti δ) := by
  first
  | exact _root_.solution μ c hμ0 hμ hc hc2 φ hφ hanti
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
