import Definitions.Def_FiniteEnergyPlane_Fredholm
import Definitions.Def_HryniewiczCriterion_SelfLinking
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_comp_inv_exterior
import Theorems.Thm_FiniteEnergyPlane_isFiniteEnergyCurve_comp_affine
import Theorems.Thm_FiniteEnergyPlane_punctured_disk_asymptotics
import Theorems.Thm_FiniteEnergyPlane_tendsto_loopAction_of_isRemovablePuncture

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem exists_reebOrbit_at_infty_of_isFiniteEnergyCurve_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C η : ℝ) (hη : 0 < η) (r : ℝ) (hr : 0 ≤ r) (w : ℂ → V n)
    (hw : IsFiniteEnergyCurve H J {z | r < ‖z‖} w)
    (hact : ∀ ρ : ℝ, r < ρ → η ≤ loopAction H w (ccwLoop ρ) ∧ loopAction H w (ccwLoop ρ) ≤ C) :
    ∃ T : ℝ, η ≤ T ∧ T ≤ C ∧ Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 T) ∧
      ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ Q : ReebOrbit H, Q.T = T ∧ ∃ d : ℝ,
          TendstoCInfty (fun j => loopInS H w (ccwLoop (ρ (φ j)))) (fun t => Q.x (Q.T * t + d)) := by
  set ρ₀ : ℝ := (r + 1)⁻¹ with hρ₀def
  have hr1 : 0 < r + 1 := by linarith
  have hρ₀ : 0 < ρ₀ := inv_pos.2 hr1
  have hρc : (ρ₀ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
  have hrρ : r * ρ₀ ≤ 1 := by
    rw [hρ₀def, ← div_eq_mul_inv, div_le_one hr1]; linarith
  have h1 := (isFiniteEnergyCurve_comp_inv_exterior H hH J hJ r ρ₀ hρ₀ hrρ w hw).1
  set w₂ : ℂ → V n := fun z => w ((0 + (ρ₀ : ℂ) * z)⁻¹) with hw₂
  have h2 : IsFiniteEnergyCurve H J (ball 0 1 \ {0}) w₂ :=
    (isFiniteEnergyCurve_comp_affine H J 0 ρ₀ hρ₀ (fun z => w z⁻¹) h1).1
  have hloop : ∀ s : ℝ, loopInS H w₂ (cwLoop 0 s) = loopInS H w (ccwLoop (ρ₀ * s)⁻¹) := fun s => by
    funext t
    simp only [loopInS, hw₂, cwLoop, ccwLoop]
    congr 2
    rw [zero_add, zero_add, ← mul_assoc, mul_inv, ← Complex.exp_neg, neg_mul, neg_neg]
    push_cast
    rfl
  have hact2 : ∀ s : ℝ, loopAction H w₂ (cwLoop 0 s) = loopAction H w (ccwLoop (ρ₀ * s)⁻¹) := fun s => by
    simp only [loopAction, hloop s]
  have hlt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, r < (ρ₀ * s)⁻¹ := fun s hs => by
    rw [mul_inv, hρ₀def, inv_inv]
    have := (one_lt_inv₀ hs.1).2 hs.2
    nlinarith
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), η ≤ loopAction H w₂ (cwLoop 0 s) ∧ loopAction H w₂ (cwLoop 0 s) ≤ C := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [hact2 s]
    exact hact _ (hlt s hs)
  rcases punctured_disk_asymptotics H hH J hJ w₂ h2 with hrem | ⟨T, -, hT, -, -, hseq⟩
  · exfalso
    have h0 := tendsto_loopAction_of_isRemovablePuncture H hH J hJ w₂ hrem
    exact absurd (ge_of_tendsto h0 (hev.mono fun _ h => h.1)) (not_le.2 hη)
  have hT1 : η ≤ T := ge_of_tendsto hT (hev.mono fun _ h => h.1)
  have hT2 : T ≤ C := le_of_tendsto hT (hev.mono fun _ h => h.2)
  have hT0 : 0 < T := hη.trans_le hT1
  have hinv : Tendsto (fun ρ : ℝ => (ρ₀ * ρ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.const_mul_atTop hρ₀)
  have hinv2 : ∀ ρ : ℝ, (ρ₀ * (ρ₀ * ρ)⁻¹)⁻¹ = ρ := fun ρ => by
    rw [mul_inv ρ₀ ρ, ← mul_assoc, mul_inv_cancel₀ hρ₀.ne', one_mul, inv_inv]
  refine ⟨T, hT1, hT2, ?_, fun ρ hρ => ?_⟩
  · refine (hT.comp hinv).congr fun ρ => ?_
    rw [Function.comp_apply, hact2, hinv2]
  have hmax : ∀ j, 0 < max (ρ j) 1 := fun j => lt_max_of_lt_right one_pos
  have hρ' : Tendsto (fun j => max (ρ j) 1) atTop atTop := tendsto_atTop_mono (fun j => le_max_left _ _) hρ
  obtain ⟨φ, hφ, P, hP, d, hd⟩ := hseq (fun j => (ρ₀ * max (ρ j) 1)⁻¹) (fun j => inv_pos.2 (mul_pos hρ₀ (hmax j)))
    ((hinv.comp hρ').mono_right nhdsWithin_le_nhds)
  have hPT : P.T = T := by rw [hP, abs_of_pos hT0]
  refine ⟨φ, hφ, P, hPT, d, fun m => ?_⟩
  have hm := Metric.tendstoUniformly_iff.1 (hd m)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hm ε hε, (hρ.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)] with j hj hj1 t
  have h3 := hj t
  rw [hloop, hinv2, max_eq_left (show 1 ≤ ρ (φ j) from hj1)] at h3
  rw [← hPT] at h3
  exact h3

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C η : ℝ) (hη : 0 < η) (r : ℝ) (hr : 0 ≤ r) (w : ℂ → V n)
    (hw : IsFiniteEnergyCurve H J {z | r < ‖z‖} w)
    (hact : ∀ ρ : ℝ, r < ρ → η ≤ loopAction H w (ccwLoop ρ) ∧ loopAction H w (ccwLoop ρ) ≤ C) :
    ∃ T : ℝ, η ≤ T ∧ T ≤ C ∧ Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 T) ∧
      ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ Q : ReebOrbit H, Q.T = T ∧ ∃ d : ℝ,
          TendstoCInfty (fun j => loopInS H w (ccwLoop (ρ (φ j)))) (fun t => Q.x (Q.T * t + d)) :=
  exists_reebOrbit_at_infty_of_isFiniteEnergyCurve_aux H hH J hJ C η hη r hr w hw hact

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Asymptotics at `∞` of a finite-energy curve with positive action (Hofer (1993); Hryniewicz (2014), § 2.2). Let `w` be a
finite-energy curve on `{r < |z|}` whose actions on the circles `|z| = ρ` lie in `[η, C]`, `η > 0`. Then these actions converge as
`ρ → ∞` to some `T ∈ [η, C]`, and for every sequence `ρ_j → ∞` a subsequence of the loops of `w` on `|z| = ρ_j` converges in `C^∞`
to a parametrization of a periodic orbit of period `T`. -/
theorem exists_reebOrbit_at_infty_of_isFiniteEnergyCurve {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (C η : ℝ) (hη : 0 < η) (r : ℝ) (hr : 0 ≤ r) (w : ℂ → V n)
    (hw : IsFiniteEnergyCurve H J {z | r < ‖z‖} w)
    (hact : ∀ ρ : ℝ, r < ρ → η ≤ loopAction H w (ccwLoop ρ) ∧ loopAction H w (ccwLoop ρ) ≤ C) :
    ∃ T : ℝ, η ≤ T ∧ T ≤ C ∧ Tendsto (fun ρ : ℝ => loopAction H w (ccwLoop ρ)) atTop (𝓝 T) ∧
      ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ Q : ReebOrbit H, Q.T = T ∧ ∃ d : ℝ,
          TendstoCInfty (fun j => loopInS H w (ccwLoop (ρ (φ j)))) (fun t => Q.x (Q.T * t + d)) := by
  first
  | exact _root_.solution H hH J hJ C η hη r hr w hw hact
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
