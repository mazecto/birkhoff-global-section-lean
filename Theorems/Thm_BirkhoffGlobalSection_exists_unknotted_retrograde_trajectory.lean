import Definitions.Def_BirkhoffGlobalSection
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Theorems.Thm_BirkhoffGlobalSection_birkhoff_shooting_half_orbit_no_rest
import Theorems.Thm_BirkhoffGlobalSection_geometric_trajectory_of_half_orbit
import Theorems.Thm_BirkhoffGlobalSection_disk_and_linking_of_symmetric_orbit
import Theorems.Thm_BirkhoffGlobalSection_left_energy_component_radial_derivative_pos
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_position_velocity
import Theorems.Thm_BirkhoffGlobalSection_leviCivita_smoothAt_of_secondCollisionFree
import Theorems.Thm_HryniewiczCriterion_isUnknotted_of_disk_in_unit_sphere
import Theorems.Thm_HryniewiczCriterion_hasSelfLinkingNumber_of_loop
import Mathlib

section




namespace BirkhoffGlobalSection

open Set
open scoped ContDiff

namespace T116B

/-- Reduction of the real line to a half period. -/
private theorem reduce (L : ℝ) (hL : 0 < L) (t : ℝ) :
    ∃ a ∈ Icc (0 : ℝ) L, ∃ n : ℤ, t = a + 2 * L * n ∨ t = -a + 2 * L * n := by
  have h2 : 0 < 2 * L := by linarith
  obtain ⟨n, hn, -⟩ := existsUnique_zsmul_near_of_pos h2 t
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at hn
  by_cases h : t - 2 * L * n ≤ L
  · exact ⟨t - 2 * L * n, ⟨by nlinarith [hn.1], h⟩, n, Or.inl (by ring)⟩
  · push Not at h
    exact ⟨2 * L * (n + 1) - t, ⟨by nlinarith [hn.2], by nlinarith⟩, n + 1,
      Or.inr (by push_cast; ring)⟩

/-- A property that is invariant under the two symmetries holds everywhere if it holds on the half
period. -/
private theorem all_of_half (L : ℝ) (hL : 0 < L) (p : ℝ → Prop) (h1 : ∀ t, p t → p (t + 2 * L))
    (h1' : ∀ t, p (t + 2 * L) → p t) (h2 : ∀ t, p t → p (-t)) (h : ∀ t ∈ Icc 0 L, p t) (t : ℝ) :
    p t := by
  have hz : ∀ n : ℤ, ∀ t, p t → p (t + 2 * L * n) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t ht; simpa using ht
    | succ n ih =>
      intro t ht
      have := h1 _ (ih t ht)
      convert this using 1; push_cast; ring
    | pred n ih =>
      intro t ht
      refine h1' _ ?_
      have := ih t ht
      convert this using 1; push_cast; ring
  obtain ⟨a, ha, n, hn | hn⟩ := reduce L hL t
  · rw [hn]; exact hz n a (h a ha)
  · rw [hn]; exact hz n (-a) (h2 a (h a ha))

private theorem fderiv_eq (K : Phase → ℝ) (s v : Phase) :
    fderiv ℝ K s v = -v 0 * hamiltonianVectorField K s 2 - v 1 * hamiltonianVectorField K s 3 +
      v 2 * hamiltonianVectorField K s 0 + v 3 * hamiltonianVectorField K s 1 := by
  have h : v = v 0 • coordinateVector 0 + v 1 • coordinateVector 1 + v 2 • coordinateVector 2
      + v 3 • coordinateVector 3 := by
    ext i; fin_cases i <;> simp [coordinateVector]
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]
  simp only [hamiltonianVectorField, partialDerivative, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem hvf_smooth (μ c : ℝ) (s : Phase) (hD : 0 < secondCollisionDistanceSq s) :
    ContDiffAt ℝ ∞ (hamiltonianVectorField (leviCivitaHamiltonian μ c)) s := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (leviCivitaHamiltonian μ c)) s :=
    (leviCivita_smoothAt_of_secondCollisionFree μ c s hD).fderiv_right (by simp)
  have h2 : ∀ j, ContDiffAt ℝ ∞ (fun x => partialDerivative (leviCivitaHamiltonian μ c) x j) s :=
    fun j => h1.clm_apply contDiffAt_const
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact h2 2
  · exact h2 3
  · exact (h2 0).neg
  · exact (h2 1).neg

/-- Trajectories are smooth. -/
private theorem traj_smooth (X : Phase → Phase) (γ : ℝ → Phase) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hX : ∀ t, ContDiffAt ℝ ∞ X (γ t)) : ContDiff ℝ ∞ γ := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt)
  | succ n ih =>
    have h1 : deriv γ = fun t => X (γ t) := funext fun t => (hγ t).deriv
    have h2 : ContDiff ℝ n (fun t => X (γ t)) := contDiff_iff_contDiffAt.2 fun t =>
      ((hX t).of_le (by exact_mod_cast le_top)).comp t ih.contDiffAt
    push_cast
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun t => (hγ t).differentiableAt, by simp, by rw [h1]; exact h2⟩

end T116B

open T116B

private theorem exists_unknotted_retrograde_trajectory_aux (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      ∀ H : HryniewiczCriterion.R4 → ℝ, HryniewiczCriterion.IsStrictlyStarShapedLevel H →
        (∀ s : Phase, H ![s 2, s 0, s 3, s 1] = 1 ↔ s ∈ leftEnergyComponent μ c) →
        ∀ P : HryniewiczCriterion.PeriodicOrbit H, P.IsPrime →
          P.image = (fun s : Phase => ![s 2, s 0, s 3, s 1]) ''
            orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) →
          HryniewiczCriterion.IsUnknotted H P ∧
            HryniewiczCriterion.HasSelfLinkingNumber H P (-1) := by
  obtain ⟨x, T, hT, hx0, hx3, hx1, he1, he2, he0, hlow, hmono, hrest0⟩ :=
    birkhoff_shooting_half_orbit_no_rest μ c hμ0 hμ1 hc φ hφ
  obtain ⟨⟨δ, hδx, hδT, hgeo⟩, hper, hrefl⟩ := geometric_trajectory_of_half_orbit μ c hμ0 hμ1 hc φ hφ
    x T hT hx0 hx3 hx1 he1 he2 he0 hlow hmono
  refine ⟨δ, hgeo, ?_⟩
  set γ : ℝ → Phase := fun t => ((φ t x : LeftEnergyState μ c) : Phase) with hγdef
  set K := leviCivitaHamiltonian μ c with hK
  have hmem : ∀ t, γ t ∈ leftEnergyComponent μ c := fun t => (φ t x).2
  have hloc : ∀ s ∈ leftEnergyComponent μ c, K s = 0 ∧ 0 < secondCollisionDistanceSq s := fun s hs =>
    show s ∈ regularEnergyLocus μ c from connectedComponentIn_subset _ _ hs
  have hd : ∀ t, HasDerivAt γ (hamiltonianVectorField K (γ t)) t := by
    intro t
    have h0 : HasDerivAt (fun u : ℝ => ((φ u (φ t x) : LeftEnergyState μ c) : Phase))
        (hamiltonianVectorField K (γ t)) (t - t) := by
      rw [sub_self]; exact hφ (φ t x)
    refine (HasDerivAt.comp_sub_const t t h0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => ?_)
    show ((φ u x : LeftEnergyState μ c) : Phase) = ((φ (u - t) (φ t x) : LeftEnergyState μ c) : Phase)
    rw [← Flow.map_add]; congr 2; ring
  have hX : ∀ s : Phase, relativePosition μ s 0 = 2 * (s 0 ^ 2 - s 1 ^ 2) := fun s => by
    simp [relativePosition, leviCivitaPosition]
  have hY : ∀ s : Phase, relativePosition μ s 1 = 4 * s 0 * s 1 := fun s => by
    simp [relativePosition, leviCivitaPosition]
  have hz : ∀ t, ¬ (γ t 0 = 0 ∧ γ t 1 = 0) := by
    intro t h
    have := hgeo.1 t
    rw [hδx] at this
    simp only [zNormSq] at this
    have h1 : ((φ t x : LeftEnergyState μ c) : Phase) 0 = 0 := h.1
    have h2 : ((φ t x : LeftEnergyState μ c) : Phase) 1 = 0 := h.2
    rw [h1, h2] at this; norm_num at this
  have hvel := fun t => leviCivita_position_velocity μ c (γ t) (hloc _ (hmem t)).2
  have hrest : ∀ t, ¬ (hamiltonianVectorField K (γ t) 0 = 0 ∧ hamiltonianVectorField K (γ t) 1 = 0) := by
    have hneg : ∀ t, (hamiltonianVectorField K (γ (t + 2 * T)) 0 = -hamiltonianVectorField K (γ t) 0 ∧
        hamiltonianVectorField K (γ (t + 2 * T)) 1 = -hamiltonianVectorField K (γ t) 1) := by
      intro t
      rw [(hvel _).1, (hvel _).2, (hvel t).1, (hvel t).2, show γ (t + 2 * T) = -γ t from hper t]
      simp only [Pi.neg_apply]
      constructor <;> ring
    have hrf : ∀ t, (hamiltonianVectorField K (γ (-t)) 0 = hamiltonianVectorField K (γ t) 0 ∧
        hamiltonianVectorField K (γ (-t)) 1 = -hamiltonianVectorField K (γ t) 1) := by
      intro t
      rw [(hvel _).1, (hvel _).2, (hvel t).1, (hvel t).2, show γ (-t) = _ from hrefl t]
      simp only [Pi.neg_apply, jacobiQ₂Reflection, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor <;> ring
    refine all_of_half T hT _ (fun t h h' => h ?_) (fun t h h' => h ?_) (fun t h h' => h ?_) hrest0
    · rw [(hneg t).1, (hneg t).2, neg_eq_zero, neg_eq_zero] at h'; exact h'
    · rw [(hneg t).1, (hneg t).2, neg_eq_zero, neg_eq_zero]; exact h'
    · rw [(hrf t).1, (hrf t).2, neg_eq_zero] at h'; exact h'
  let g : ℝ → HryniewiczCriterion.R4 := fun s =>
    ![γ (4 * T * s) 2, γ (4 * T * s) 0, γ (4 * T * s) 3, γ (4 * T * s) 1]
  obtain ⟨⟨e, h1, h2, h3⟩, hlink⟩ := disk_and_linking_of_symmetric_orbit μ c hμ0 hμ1 hc γ T hT hmem hd
    hper hrefl hz hrest
    (fun a ha b hb hab => by
      have := hmono ha hb hab
      simp only [hX] at this
      show γ a 0 ^ 2 - γ a 1 ^ 2 < γ b 0 ^ 2 - γ b 1 ^ 2
      simp only [hγdef]; linarith)
    (fun t ht => by
      have := hlow t ht
      rw [hY] at this
      show γ t 0 * γ t 1 < 0
      simp only [hγdef]; linarith) g (fun _ => rfl)
  intro H hS hH P hP hPi
  have h4T : (4 * T) ≠ 0 := by positivity
  have himg : HryniewiczCriterion.radialNormalize '' P.image =
      range fun s => HryniewiczCriterion.radialNormalize (g s) := by
    rw [hPi]
    ext v; constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t / (4 * T), ?_⟩
      have e1 : 4 * T * (t / (4 * T)) = t := by field_simp
      have e2 : (antipodalTrajectoryDoubleLift φ hanti δ).point = x := hδx
      simp only [g, e1, e2, hγdef]
    · rintro ⟨s, rfl⟩
      refine ⟨g s, ⟨γ (4 * T * s), ⟨4 * T * s, ?_⟩, rfl⟩, rfl⟩
      have e2 : (antipodalTrajectoryDoubleLift φ hanti δ).point = x := hδx
      simp only [e2, hγdef]
  refine ⟨HryniewiczCriterion.isUnknotted_of_disk_in_unit_sphere H hS P e h1 h2 (by rw [h3, himg]), ?_⟩
  have hγs : ContDiff ℝ ∞ γ := traj_smooth _ γ hd fun t => hvf_smooth μ c _ (hloc _ (hmem t)).2
  have hγi : ∀ i, ContDiff ℝ ∞ fun s : ℝ => γ (4 * T * s) i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (hγs.comp (contDiff_const.mul contDiff_id))
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact hγi 2
    · exact hγi 0
    · exact hγi 3
    · exact hγi 1
  have hlev : ∀ t, H ![γ t 2, γ t 0, γ t 3, γ t 1] = 1 := fun t => (hH _).2 (hmem t)
  have hper4 : ∀ t, γ (t + 4 * T) = γ t := fun t => by
    have e1 := hper (t + 2 * T)
    have e2 := hper t
    rw [show t + 4 * T = t + 2 * T + 2 * T by ring]
    show ((φ (t + 2 * T + 2 * T) x : LeftEnergyState μ c) : Phase) = _
    rw [e1, e2, neg_neg]
  refine HryniewiczCriterion.hasSelfLinkingNumber_of_loop (-1) H hS P hP g hgs (fun s => ?_) ?_ ?_ hlink
    himg.symm
  · simp only [g]; rw [mul_add, mul_one, hper4]
  · -- embedded after radial projection
    intro s t m hm he
    have hg0 : g t ≠ 0 := fun h => by
      have h4 := hS.2.2 (g t) (hlev _)
      rw [h] at h4; simp at h4
    have hm1 : m = 1 := (hS.2.1 _ hg0).unique ⟨hm, by rw [← he]; exact hlev _⟩
      ⟨one_pos, by rw [one_smul]; exact hlev _⟩
    rw [hm1, one_smul] at he
    have he' : γ (4 * T * s) = γ (4 * T * t) := by
      ext i; fin_cases i
      · exact congrFun he 1
      · exact congrFun he 3
      · exact congrFun he 0
      · exact congrFun he 2
    have he2 : φ (4 * T * s) x = φ (4 * T * t) x := Subtype.ext he'
    -- the difference of times is a period
    have hp1 : ∀ r, φ (r + 4 * T) x = φ r x := fun r => Subtype.ext (hper4 r)
    have hpz : Function.Periodic (fun r => φ r x) (4 * T) := hp1
    have hdiff : φ (4 * T * s - 4 * T * t) x = x := by
      have h5 := congrArg (φ (-(4 * T * t))) he2
      rw [← Flow.map_add, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h5
      rw [← h5]; congr 1; ring
    refine ⟨⌊s - t⌋, ?_⟩
    set n : ℤ := ⌊s - t⌋
    have hf1 : (n : ℝ) ≤ s - t := Int.floor_le _
    have hf2 : s - t < n + 1 := Int.lt_floor_add_one _
    set r := 4 * T * (s - t - n) with hr
    have hr0 : 0 ≤ r := mul_nonneg (by positivity) (by linarith)
    have hr1 : r < 4 * T := by
      have : r < 4 * T * 1 := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      linarith
    have hrx : φ r x = x := by
      have h6 := hpz.sub_int_mul_eq n (x := 4 * T * s - 4 * T * t)
      rw [hdiff] at h6
      rw [← h6]; congr 1; rw [hr]; ring
    have hr00 : r = 0 := by
      by_contra hne
      have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
      have hprime := δ.prime
      rw [hδx, hδT] at hprime
      rcases lt_trichotomy r (2 * T) with h | h | h
      · exact (hprime r hrp h).1 (by rw [hrx])
      · have h7 := hper 0
        rw [zero_add, ← h] at h7
        have h8 : (x : Phase) = -(x : Phase) := by
          rw [hrx, Flow.map_zero_apply] at h7; exact h7
        exact hx1 (by have := congrFun h8 1; simp only [Pi.neg_apply] at this; linarith)
      · refine (hprime (r - 2 * T) (by linarith) (by linarith)).2 ?_
        have h7 := hper (r - 2 * T)
        rw [sub_add_cancel, hrx] at h7
        rw [h7, neg_neg]
    have := (mul_eq_zero.1 hr00).resolve_left h4T
    linarith
  · -- positively transverse
    intro s
    have hlin : HasDerivAt (fun s : ℝ => 4 * T * s) (4 * T) s := by
      simpa using (hasDerivAt_id s).const_mul (4 * T)
    have h5 := hasDerivAt_pi.1 ((hd (4 * T * s)).scomp s hlin)
    set S := γ (4 * T * s) with hSdef
    have h6 : HasDerivAt g ![4 * T * hamiltonianVectorField K S 2, 4 * T * hamiltonianVectorField K S 0,
        4 * T * hamiltonianVectorField K S 3, 4 * T * hamiltonianVectorField K S 1] s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact h5 2
      · exact h5 0
      · exact h5 3
      · exact h5 1
    have h7 := left_energy_component_radial_derivative_pos μ c hμ0 hμ1 hc S (hmem _)
    rw [T116B.fderiv_eq] at h7
    rw [h6.deriv]
    have h8 : HryniewiczCriterion.liouvilleForm (g s) ![4 * T * hamiltonianVectorField K S 2,
        4 * T * hamiltonianVectorField K S 0, 4 * T * hamiltonianVectorField K S 3,
        4 * T * hamiltonianVectorField K S 1] =
          2 * T * (-S 0 * hamiltonianVectorField K S 2 - S 1 * hamiltonianVectorField K S 3 +
            S 2 * hamiltonianVectorField K S 0 + S 3 * hamiltonianVectorField K S 1) := by
      show (S 2 * (4 * T * hamiltonianVectorField K S 0) - S 0 * (4 * T * hamiltonianVectorField K S 2) +
        S 3 * (4 * T * hamiltonianVectorField K S 1) -
        S 1 * (4 * T * hamiltonianVectorField K S 3)) / 2 = _
      ring
    rw [h8]; exact mul_pos (by positivity) h7

end BirkhoffGlobalSection

open BirkhoffGlobalSection

private theorem solution (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      ∀ H : HryniewiczCriterion.R4 → ℝ, HryniewiczCriterion.IsStrictlyStarShapedLevel H →
        (∀ s : Phase, H ![s 2, s 0, s 3, s 1] = 1 ↔ s ∈ leftEnergyComponent μ c) →
        ∀ P : HryniewiczCriterion.PeriodicOrbit H, P.IsPrime →
          P.image = (fun s : Phase => ![s 2, s 0, s 3, s 1]) ''
            orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) →
          HryniewiczCriterion.IsUnknotted H P ∧
            HryniewiczCriterion.HasSelfLinkingNumber H P (-1) :=
  exists_unknotted_retrograde_trajectory_aux μ c hμ0 hμ1 hc φ hφ hanti

end

namespace BirkhoffGlobalSection

/-- An unknotted retrograde orbit. Below the first critical value there is a geometric Birkhoff
retrograde trajectory whose closed double lift is an unknot with self-linking number `-1`. The knot
invariants are those of periodic orbits on strictly star-shaped levels `{H = 1}` in the coordinates
`(q₁, p₁, q₂, p₂) = (w₁, z₁, w₂, z₂)`; they are stated for every such `H` whose level is the selected
Levi-Civita component and every prime periodic orbit `P` with the same image as the double lift. -/
theorem exists_unknotted_retrograde_trajectory (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c) (φ : Flow ℝ (LeftEnergyState μ c))
    (hφ : IsLeviCivitaHamiltonianFlow μ c φ) (hanti : IsAntipodallyEquivariantFlow μ c φ) :
    ∃ δ : AntipodalPeriodicTrajectory φ, IsGeometricBirkhoffRetrogradeTrajectory φ δ ∧
      ∀ H : HryniewiczCriterion.R4 → ℝ, HryniewiczCriterion.IsStrictlyStarShapedLevel H →
        (∀ s : Phase, H ![s 2, s 0, s 3, s 1] = 1 ↔ s ∈ leftEnergyComponent μ c) →
        ∀ P : HryniewiczCriterion.PeriodicOrbit H, P.IsPrime →
          P.image = (fun s : Phase => ![s 2, s 0, s 3, s 1]) ''
            orbitSet (antipodalTrajectoryDoubleLift φ hanti δ) →
          HryniewiczCriterion.IsUnknotted H P ∧
            HryniewiczCriterion.HasSelfLinkingNumber H P (-1) := by
  first
  | exact _root_.solution μ c hμ0 hμ1 hc φ hφ hanti
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
