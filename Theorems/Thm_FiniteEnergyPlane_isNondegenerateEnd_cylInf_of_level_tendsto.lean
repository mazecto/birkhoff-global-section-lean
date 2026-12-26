import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_piDs_zero_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_exists_loopInS_close_of_level_tendsto
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_cylInf_of_loops_close_of_hasLoopWind
import Theorems.Thm_FiniteEnergyPlane_isNondegenerateEnd_comp_smul
import Theorems.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.Thm_FiniteEnergyPlane_piDs_shiftA_comp_affine
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn

section


open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open FiniteEnergyPlane

namespace FiniteEnergyPlane

private theorem isNondegenerateEnd_cylInf_of_level_tendsto_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (hend : ∀ k, IsNondegenerateEnd (Hs k) (u k) cylInf (Ps k) 1)
    (hclose : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ᶠ k in atTop, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 := by
  -- a circle around the punctures
  obtain ⟨R₀, hR₀⟩ := Γ.finite_toSet.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hext : ∀ z : ℂ, R < ‖z‖ → z ∈ ((↑Γ)ᶜ : Set ℂ) := fun z hz h => by
    linarith [hR₀ z h, le_max_left R₀ 1]
  have hUo : IsOpen ((↑Γ)ᶜ : Set ℂ) := Γ.finite_toSet.isClosed.isOpen_compl
  have hccwn : ∀ {ρ : ℝ}, 0 < ρ → ∀ t, ‖ccwLoop ρ t‖ = ρ := fun {ρ} hρ t => by
    unfold ccwLoop
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  have hmem : ∀ ρ > R, ∀ t, ccwLoop ρ t ∈ ((↑Γ)ᶜ : Set ℂ) := fun ρ hρ t =>
    hext _ (by rw [hccwn (hR0.trans hρ)]; exact hρ)
  have hscale : ∀ ρ t : ℝ, R • ccwLoop ρ t = ccwLoop (R * ρ) t := fun ρ t => by
    unfold ccwLoop; rw [Complex.real_smul]; push_cast; ring
  -- the rescaled curve
  set w' : ℂ → V 1 := fun z => w (R • z) with hw'
  have hfe : IsFiniteEnergyCurve H J {z | 1 < ‖z‖} w' := by
    have h := (rescale_isFiniteEnergyCurve H hH J hJ _ hUo w hw 0 R hR0 1 one_pos).1
    simp only [zero_add, one_smul] at h
    have hsub : {z : ℂ | 1 < ‖z‖} ⊆ {z | R • z ∈ ((↑Γ)ᶜ : Set ℂ)} := fun z hz => hext _ (by
      rw [norm_smul, Real.norm_of_nonneg hR0.le]
      exact lt_mul_of_one_lt_right hR0 hz)
    exact ⟨h.1.mono hsub, fun z hz => h.2.1 z (hsub hz), fun z hz => h.2.2.1 z (hsub hz),
      lt_of_le_of_lt (iSup₂_mono fun φ _ => lintegral_mono_set hsub) h.2.2.2⟩
  have hbig : ∀ {a ρ : ℝ}, max a 2 ≤ ρ → R < R * ρ ∧ a ≤ R * ρ := by
    intro a ρ h
    have h2 : 2 ≤ ρ := (le_max_right _ _).trans h
    have h1 : 1 ≤ R := le_max_right _ _
    exact ⟨by nlinarith, by nlinarith [(le_max_left _ _).trans h]⟩
  have hend' : IsNondegenerateEnd H w' cylInf P 1 := by
    refine isNondegenerateEnd_cylInf_of_loops_close_of_hasLoopWind H hH J hJ P hcz w' hfe
      (fun ε hε => ?_) ⟨2, fun ρ hρ hne => ?_⟩
    · obtain ⟨ρ₀, hρ₀⟩ := hclose ε hε
      refine ⟨max ρ₀ 2, fun ρ hρ => ?_⟩
      obtain ⟨h1, h2⟩ := hbig hρ
      obtain ⟨d, hd⟩ := exists_loopInS_close_of_level_tendsto H hH Hs hHs hconv P _ hUo u
        (fun k => (hu k).1.1.mono (Set.subset_univ _)) (fun k z _ => (hu k).1.2.1 z trivial) w hw.1
        hw.2.1 c hc hvw (ccwLoop (R * ρ)) (hmem _ h1) ε
        (hρ₀.mono fun k hk => hk _ h2).frequently
      refine ⟨d, fun t => ?_⟩
      have := hd t
      simp only [loopInS, hw', hscale] at this ⊢
      exact this
    · obtain ⟨h1, -⟩ := hbig (a := 2) (by simpa using hρ)
      have hρ0 : 0 < ρ := by linarith
      obtain ⟨-, hprojs, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
      have hpi : ∀ t, piDs H w' (ccwLoop ρ t) = (R : ℂ) * piDs H w (ccwLoop (R * ρ) t) := by
        intro t
        have hz : (0 : ℂ) + (R : ℂ) * ccwLoop ρ t = ccwLoop (R * ρ) t := by
          rw [zero_add, ← Complex.real_smul, hscale]
        have hzU := hmem _ h1 t
        have h := piDs_shiftA_comp_affine H hH w 0 R 0 (ccwLoop ρ t)
          (by rw [hz]; filter_upwards [hUo.mem_nhds hzU] with y hy using hw.2.1 y hy)
          (by
            rw [hz]
            exact ((hprojs.contDiffAt ((isOpen_ne : IsOpen {y : V 1 | y ≠ 0}).mem_nhds
              (hw.2.1 _ hzU))).comp _ (hw.1.contDiffAt (hUo.mem_nhds hzU))).differentiableAt
              (by simp))
        rw [hz] at h
        rw [← h]
        congr 1
        funext z
        simp [shiftA, hw', Complex.real_smul]
      have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
      have hwd := hasLoopWind_piDs_zero_of_level_tendsto H hH Hs hHs hconv Js hJs u hu _ hUo w hw.1
        hw.2.1 c hc hvw (R * ρ) (mul_pos hR0 hρ0) (hmem _ h1) (fun t h0 => hne t (by
          rw [hpi, h0, mul_zero]))
      simp only [hpi]
      refine hasLoopWind_of_re_conj_mul_pos hwd (continuous_const.mul hwd.1)
        (fun t => by simp only [hwd.2.1 t]) fun t => ?_
      set f := piDs H w (ccwLoop (R * ρ) t) with hf
      have hf0 : f ≠ 0 := hwd.2.2.1 t
      have e : starRingEnd ℂ f * ((R : ℂ) * f) = ((R * Complex.normSq f : ℝ) : ℂ) := by
        push_cast
        rw [Complex.normSq_eq_conj_mul_self]; ring
      rw [e, Complex.ofReal_re]
      exact mul_pos hR0 (Complex.normSq_pos.2 hf0)
  have h := isNondegenerateEnd_comp_smul H w' P hend' R⁻¹ (inv_pos.2 hR0)
  have e : (fun z : ℂ => w' (R⁻¹ • z)) = w := by
    funext z
    simp only [hw', smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
  rwa [e] at h

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (hend : ∀ k, IsNondegenerateEnd (Hs k) (u k) cylInf (Ps k) 1)
    (hclose : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ᶠ k in atTop, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 :=
  isNondegenerateEnd_cylInf_of_level_tendsto_aux H hH Hs hHs hconv J hJ Js hJs hJconv P hP hcz Ps hPs hPT u hu hend hclose Γ w hw c hc hvw

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Exponential convergence at `∞` for limits of fast planes with converging contact forms (Hryniewicz (2014), § 3.3 and
Appendix B). Let `Hs k → H` and `Js k → J` in `C^∞_loc(ℝ⁴)`, with strictly star-shaped levels and compatible structures. Let `P`
be a prime periodic orbit of `H` of Conley–Zehnder index at least `3`, possibly degenerate, and let `Ps k` be periodic orbits of
`Hs k` with the same image and period. Let `u k` be fast finite-energy planes for `(Hs k, Js k)` asymptotic to `Ps k` whose loops on
large circles are close to parametrizations of `P`, uniformly in `k`. If translates `c k • u k` converge in `C^∞_loc` off a
finite set to a finite-energy curve `w` for `(H, J)`, then `w` converges exponentially to `P` at `∞` in the sense of
`IsNondegenerateEnd`. -/
theorem isNondegenerateEnd_cylInf_of_level_tendsto (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Hs : ℕ → V 1 → ℝ) (hHs : ∀ k, IsStrictlyStarShapedLevel (Hs k))
    (hconv : JHolomorphic.TendstoCInftyLocOn Hs H Set.univ)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Js : ℕ → V 1 → V 1 →L[ℝ] V 1) (hJs : ∀ k, IsCompatibleXiStructure (Hs k) (Js k))
    (hJconv : JHolomorphic.TendstoCInftyLocOn Js J Set.univ)
    (P : ReebOrbit H) (hP : P.IsPrime) (hcz : P.IsCZAtLeast 3)
    (Ps : ∀ k, ReebOrbit (Hs k)) (hPs : ∀ k, Set.range (Ps k).x = Set.range P.x) (hPT : ∀ k, (Ps k).T = P.T)
    (u : ℕ → ℂ → V 1) (hu : ∀ k, IsFastPlane (Hs k) (Js k) (u k))
    (hend : ∀ k, IsNondegenerateEnd (Hs k) (u k) cylInf (Ps k) 1)
    (hclose : ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ᶠ k in atTop, ∀ ρ ≥ ρ₀, ∃ d : ℝ, ∀ t : ℝ,
      ‖loopInS (Hs k) (u k) (ccwLoop ρ) t - P.x (P.T * t + d)‖ ≤ ε)
    (Γ : Finset ℂ) (w : ℂ → V 1) (hw : IsFiniteEnergyCurve H J (↑Γ)ᶜ w)
    (c : ℕ → ℝ) (hc : ∀ k, 0 < c k)
    (hvw : JHolomorphic.TendstoCInftyLocOn (fun k z => c k • u k z) w (↑Γ)ᶜ) :
    IsNondegenerateEnd H w cylInf P 1 := by
  first
  | exact _root_.solution H hH Hs hHs hconv J hJ Js hJs hJconv P hP hcz Ps hPs hPT u hu hend hclose Γ w hw c hc hvw
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
