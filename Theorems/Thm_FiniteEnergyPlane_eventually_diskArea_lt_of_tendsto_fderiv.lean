import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_diskArea_lt_top

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem npo_otm (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  unfold omega0 dot
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

private theorem npo_omega_cont : Continuous (fun p : V 1 × V 1 => omega0 p.1 p.2) := by
  simp only [npo_otm]
  fun_prop

private theorem npo_ot {ι : Type*} {l : Filter ι} {u v : ι → V 1} {u₀ v₀ : V 1}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun p => omega0 (u p) (v p)) l (𝓝 (omega0 u₀ v₀)) := by
  have a := tendsto_pi_nhds.1 hu
  have b := tendsto_pi_nhds.1 hv
  simp only [npo_otm]
  exact ((((a 0).mul (b 1)).sub ((a 1).mul (b 0))).add ((a 2).mul (b 3))).sub ((a 3).mul (b 2))

private theorem npo_ap {ι : Type*} {l : Filter ι} {L : ι → ℂ →L[ℝ] V 1} {L₀ : ℂ →L[ℝ] V 1}
    (h : Tendsto L l (𝓝 L₀)) (v : ℂ) : Tendsto (fun p => L p v) l (𝓝 (L₀ v)) :=
  ((ContinuousLinearMap.apply ℝ (V 1) v).continuous.tendsto L₀).comp h

private theorem npo_area {P : Type*} [TopologicalSpace P] (E : P → ℂ → V 1) (p₀ : P)
    (he : ContDiff ℝ 1 (E p₀))
    (hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun q : P × ℂ => fderiv ℝ (E q.1) q.2)
      (𝓝 (p₀, z)) (𝓝 (fderiv ℝ (E p₀) z)))
    (C : ℝ≥0∞) (hC : diskArea (E p₀) < C) :
    ∀ᶠ p in 𝓝 p₀, diskArea (E p) < C := by
  have hc : Continuous (fderiv ℝ (E p₀)) := he.continuous_fderiv (by simp)
  have hw : Continuous (fun z => omega0 (ds (E p₀) z) (dt (E p₀) z)) :=
    npo_omega_cont.comp ((hc.clm_apply continuous_const).prodMk (hc.clm_apply continuous_const))
  obtain ⟨η, hη, hηC⟩ : ∃ η : ℝ, 0 < η ∧ diskArea (E p₀) + ENNReal.ofReal (η * π) < C := by
    have hcont : Tendsto (fun η : ℝ => diskArea (E p₀) + ENNReal.ofReal (η * π)) (𝓝[>] 0)
        (𝓝 (diskArea (E p₀) + ENNReal.ofReal (0 * π))) :=
      ((continuous_const.add (ENNReal.continuous_ofReal.comp
        (continuous_id.mul continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : diskArea (E p₀) + ENNReal.ofReal (0 * π) < C := by
      rwa [zero_mul, ENNReal.ofReal_zero, add_zero]
    have h1 := hcont.eventually_lt_const h0
    obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨η, h3, h2⟩
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ closedBall (0 : ℂ) 1,
      omega0 (ds (E p) z) (dt (E p) z) < omega0 (ds (E p₀) z) (dt (E p₀) z) + η := by
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
    have a1 : Tendsto (fun q : P × ℂ => ds (E q.1) q.2) (𝓝 (p₀, z)) (𝓝 (ds (E p₀) z)) :=
      npo_ap (hlim z hz) _
    have a2 : Tendsto (fun q : P × ℂ => dt (E q.1) q.2) (𝓝 (p₀, z)) (𝓝 (dt (E p₀) z)) :=
      npo_ap (hlim z hz) _
    have h1 : Tendsto (fun q : P × ℂ => omega0 (ds (E q.1) q.2) (dt (E q.1) q.2)) (𝓝 (p₀, z))
        (𝓝 (omega0 (ds (E p₀) z) (dt (E p₀) z))) :=
      npo_ot a1 a2
    have h2 : Tendsto (fun q : P × ℂ => omega0 (ds (E p₀) q.2) (dt (E p₀) q.2) + η) (𝓝 (p₀, z))
        (𝓝 (omega0 (ds (E p₀) z) (dt (E p₀) z) + η)) :=
      ((hw.comp continuous_snd).tendsto (p₀, z)).add_const η
    exact h1.eventually_lt h2 (by linarith)
  filter_upwards [hev] with p hp
  have hvol : volume (ball (0 : ℂ) 1) = ENNReal.ofReal π := by
    rw [Complex.volume_ball]
    simp [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
    rfl
  refine lt_of_le_of_lt ?_ hηC
  calc diskArea (E p) ≤ ∫⁻ z in ball (0 : ℂ) 1,
        (ENNReal.ofReal (omega0 (ds (E p₀) z) (dt (E p₀) z)) + ENNReal.ofReal η) := by
        refine setLIntegral_mono (by
          exact (ENNReal.measurable_ofReal.comp hw.measurable).add_const _) fun z hz => ?_
        exact (ENNReal.ofReal_le_ofReal (hp z (ball_subset_closedBall hz)).le).trans
          ENNReal.ofReal_add_le
    _ = diskArea (E p₀) + ENNReal.ofReal (η * π) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol,
          ← ENNReal.ofReal_mul hη.le]
        rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

private theorem solution {P : Type*} [TopologicalSpace P] (E : P → ℂ → V 1)
    (p₀ : P) (he : ContDiff ℝ 1 (E p₀))
    (hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun q : P × ℂ => fderiv ℝ (E q.1) q.2)
      (𝓝 (p₀, z)) (𝓝 (fderiv ℝ (E p₀) z)))
    (C : ℝ≥0∞) (hC : diskArea (E p₀) < C) :
    ∀ᶠ p in 𝓝 p₀, diskArea (E p) < C :=
  npo_area E p₀ he hlim C hC

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- Upper semicontinuity of the positive `dλ₀`-area. Let `E p` be a family of maps `ℂ → V 1` with `E p₀` of class `C¹`, such that
`D(E p)(w) → D(E p₀)(z)` as `(p, w) → (p₀, z)` for every `z` in the closed unit disk. If `E p₀` has area less than `C`, then so has
`E p` for all `p` near `p₀`. -/
theorem eventually_diskArea_lt_of_tendsto_fderiv {P : Type*} [TopologicalSpace P] (E : P → ℂ → V 1)
    (p₀ : P) (he : ContDiff ℝ 1 (E p₀))
    (hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun q : P × ℂ => fderiv ℝ (E q.1) q.2)
      (𝓝 (p₀, z)) (𝓝 (fderiv ℝ (E p₀) z)))
    (C : ℝ≥0∞) (hC : diskArea (E p₀) < C) :
    ∀ᶠ p in 𝓝 p₀, diskArea (E p) < C := by
  first
  | exact _root_.solution E p₀ he hlim C hC
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
