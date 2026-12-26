import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.Determinant
import Theorems.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Theorems.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_of_tendstoCInftyLocWithin
import Theorems.Thm_FiniteEnergyPlane_exists_gradNorm_le_of_isEmbeddedHoloDisk_round
import Theorems.Thm_FiniteEnergyPlane_tendsto_of_tendsto_comp_of_injOn_isCompact
import Theorems.Thm_FiniteEnergyPlane_tendstoUniformlyOn_comp_of_injOn
import Theorems.Thm_FiniteEnergyPlane_injOn_Ico_of_hasLoopWind_one
import Theorems.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Theorems.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le
import Theorems.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
import Theorems.Thm_FiniteEnergyPlane_energy_le_loopAction_of_aCoord_eq_zero

section


open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma pd_isOpen (Γ : Finset ℂ) : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
  isOpen_ball.sdiff Γ.finite_toSet.isClosed

private lemma pd_sub (Γ : Set ℂ) : ball (0 : ℂ) 1 \ Γ ⊆ closedBall 0 1 \ Γ :=
  Set.sdiff_subset_sdiff_left ball_subset_closedBall

private lemma pd_isPathConnected_ball_diff (Γ : Set ℂ) (hΓ : Γ.Countable) :
    IsPathConnected (ball (0 : ℂ) 1 \ Γ) := by
  set h := (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1) with hh
  set ψ : ℂ → ℂ := fun x => (h x : ℂ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp h.continuous
  have hψinj : Function.Injective ψ := fun x y hxy => h.injective (Subtype.ext hxy)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have hG := (hΓ.preimage hψinj).isPathConnected_compl_of_one_lt_rank hrank
  have himg : ψ '' (ψ ⁻¹' Γ)ᶜ = ball (0 : ℂ) 1 \ Γ := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨(h x).2, hx⟩
    · rintro ⟨hy, hyΓ⟩
      refine ⟨h.symm ⟨y, hy⟩, ?_, ?_⟩
      · show ψ (h.symm ⟨y, hy⟩) ∉ Γ
        simp only [hψ, Homeomorph.apply_symm_apply]; exact hyΓ
      · simp only [hψ, Homeomorph.apply_symm_apply]
  rw [← himg]
  exact hG.image hψc

private lemma pd_loop_norm (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

private lemma pd_loop_mem {Γ : Finset ℂ} (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (t : ℝ) :
    ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := by
  refine ⟨by rw [mem_closedBall_zero_iff, pd_loop_norm], fun h => ?_⟩
  have := mem_ball_zero_iff.1 (hΓ h)
  rw [pd_loop_norm] at this; exact lt_irrefl _ this

private lemma pd_loop_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  exact contDiff_const.mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))

private lemma pd_loop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  unfold ccwLoop
  rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma pd_loop_surj {z : ℂ} (hz : ‖z‖ = 1) : ccwLoop 1 (Complex.arg z / (2 * π)) = z := by
  unfold ccwLoop
  have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
    congr 1; field_simp
  rw [this]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

/-- On the open disk the two notions of `C^∞_loc` convergence agree. -/
private lemma pd_interior {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) :
    JHolomorphic.TendstoCInftyLocOn f g (ball 0 1 \ N) := by
  intro K hK hKc m
  have key : ∀ (F : ℂ → V 1), ∀ z ∈ K, iteratedFDerivWithin ℝ m F (closedBall 0 1) z =
      iteratedFDeriv ℝ m F z := by
    intro F z hz
    have h1 : (closedBall (0 : ℂ) 1) =ᶠ[𝓝 z] (Set.univ : Set ℂ) :=
      eventuallyEq_univ.2 (closedBall_mem_nhds_of_mem (hK hz).1)
    rw [iteratedFDerivWithin_congr_set h1, iteratedFDerivWithin_univ]
  exact ((h K (hK.trans (pd_sub N)) hKc m).congr
    (Eventually.of_forall fun ν z hz => key _ z hz)).congr_right fun z hz => key _ z hz

/-- `C⁰` part of the convergence, as distances. -/
private lemma pd_unif {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N K : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) (hK : K ⊆ closedBall 0 1 \ N)
    (hKc : IsCompact K) : TendstoUniformlyOn f g atTop K := by
  have h0 := h K hK hKc 0
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε] with n hn z hz
  have := hn z hz
  simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp, LinearIsometryEquiv.dist_map]
    using this

private lemma pd_pointwise {f : ℕ → ℂ → V 1} {g : ℂ → V 1} {N : Set ℂ}
    (h : TendstoCInftyLocWithin f g (closedBall 0 1) N) {z : ℂ} (hz : z ∈ closedBall 0 1 \ N) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) :=
  (pd_unif h (Set.singleton_subset_iff.2 hz) isCompact_singleton).tendsto_at
    (Set.mem_singleton z)


/-- Pointwise convergence and convergence of first derivatives. -/
private theorem pd_conv_pointwise {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℕ → X → Y} {g : X → Y} {O : Set X}
    (hc : JHolomorphic.TendstoCInftyLocOn f g O) {z : X} (hz : z ∈ O) :
    Tendsto (fun k => f k z) atTop (𝓝 (g z)) ∧
      Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ g z)) := by
  have hsub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 hz
  have h0 := (hc {z} hsub isCompact_singleton 0).tendsto_at (Set.mem_singleton z)
  have h1 := (hc {z} hsub isCompact_singleton 1).tendsto_at (Set.mem_singleton z)
  constructor
  · have := (continuousMultilinearCurryFin0 ℝ X Y).continuous.tendsto _ |>.comp h0
    simpa [Function.comp_def] using this
  · have := (continuousMultilinearCurryFin1 ℝ X Y).continuous.tendsto _ |>.comp h1
    have e : ∀ F : X → Y, continuousMultilinearCurryFin1 ℝ X Y (iteratedFDeriv ℝ 1 F z) =
        fderiv ℝ F z := by
      intro F; ext v; simp [iteratedFDeriv_one_apply]
    simpa [Function.comp_def, e] using this


end FiniteEnergyPlane

-- ===== BR2 =====

/-!
# Bridge 2: the round level is strictly star-shaped
-/


namespace Bridge

noncomputable section

open FiniteEnergyPlane (roundH)

private lemma roundH_smul (r : ℝ) (y : FiniteEnergyPlane.V 1) : roundH (r • y) = r ^ 2 * roundH y := by
  simp only [roundH, FiniteEnergyPlane.dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma roundH_def (y : FiniteEnergyPlane.V 1) : roundH y = ∑ k, y k * y k := rfl

private lemma roundH_nonneg (y : FiniteEnergyPlane.V 1) : 0 ≤ roundH y := by
  rw [roundH_def]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)

private lemma roundH_pos {y : FiniteEnergyPlane.V 1} (hy : y ≠ 0) : 0 < roundH y := by
  rcases (roundH_nonneg y).lt_or_eq with h | h
  · exact h
  · exfalso; apply hy
    rw [roundH_def] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (y k))).1 h.symm
    ext k; simpa using h0 k (Finset.mem_univ _)

private lemma roundH_contDiff : ContDiff ℝ ∞ roundH := by
  unfold roundH FiniteEnergyPlane.dot
  exact ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ k)

/-- **The round sphere is a strictly star-shaped level.** -/
private theorem roundH_starShaped : FiniteEnergyPlane.IsStrictlyStarShapedLevel roundH := by
  refine ⟨roundH_contDiff, fun u hu => ?_, fun x hx => ?_⟩
  · have hN := roundH_pos hu
    have hs := Real.sqrt_pos.2 hN
    refine ⟨(Real.sqrt (roundH u))⁻¹, ⟨by positivity, ?_⟩, ?_⟩
    · rw [roundH_smul, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    · rintro r ⟨hr, h⟩
      rw [roundH_smul] at h
      have ha : (r * Real.sqrt (roundH u)) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hN.le]; exact h
      have hpos : 0 < r * Real.sqrt (roundH u) := mul_pos hr hs
      have h1 : r * Real.sqrt (roundH u) = 1 := by nlinarith
      exact eq_inv_of_mul_eq_one_left h1
  · have hd : DifferentiableAt ℝ roundH x := (roundH_contDiff.differentiable (by simp)) x
    have hl : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (fderiv ℝ roundH x x) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : (fun t : ℝ => roundH (x + t • x)) = fun t => (1 + t) ^ 2 * roundH x := by
      funext t; rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], roundH_smul]
    have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • x)) (2 * roundH x) 0 := by
      rw [e]
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (roundH x)
      exact this.congr_deriv (by simp)
    rw [h1.unique h2, show roundH x = 1 from hx]; norm_num

end

end Bridge

-- ===== HD1 =====

/-!
# Holomorphic disks in the round sphere, part 1: the standard complex structure

For the round level `roundH y = |y|²` and the constant structure `roundJ = j0`:
* the radial projection is `y / |y|` and the Reeb field is `2 j0 x`;
* the symplectization structure `J̃` equals `j0` on `ℂ² ∖ 0`.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

private lemma j0_apply_one (v : V 1) : j0 v = ![-v 1, v 0, -v 3, v 2] := by
  ext k; fin_cases k <;> rfl

private lemma j0_j0 (v : V 1) : j0 (j0 v) = -v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_add (u v : V 1) : j0 (u + v) = j0 u + j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

private lemma j0_smul (c : ℝ) (v : V 1) : j0 (c • v) = c • j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_neg (v : V 1) : j0 (-v) = -j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one]

private lemma j0_sub (u v : V 1) : j0 (u - v) = j0 u - j0 v := by
  ext k; fin_cases k <;> simp [j0_apply_one] <;> ring

private lemma dot_four (u v : V 1) : dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  show (∑ x : Fin 4, _) = _
  simp [Fin.sum_univ_four]

private lemma roundJ_apply (y v : V 1) : roundJ y v = j0 v := by
  ext k; fin_cases k <;> simp [roundJ, j0_apply_one]

private lemma roundH_eq (y : V 1) : roundH y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [roundH, dot_four]; ring

/-! ### The radial projection -/

private lemma scaleToS_round {y : V 1} (hy : y ≠ 0) :
    0 < scaleToS roundH y ∧ roundH (scaleToS roundH y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ roundH (r • y) = 1 := (Bridge.roundH_starShaped.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private lemma proj_round_mem {y : V 1} (hy : y ≠ 0) : roundH (proj roundH y) = 1 :=
  (scaleToS_round hy).2

private lemma dot_j0_j0 (u v : V 1) : dot (j0 u) (j0 v) = dot u v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

private lemma roundH_line (x v : V 1) (t : ℝ) :
    roundH (x + t • v) = roundH x + 2 * t * dot x v + t ^ 2 * roundH v := by
  rw [roundH_eq, roundH_eq, roundH_eq, dot_four]; simp; ring

private lemma fderiv_roundH (x v : V 1) : fderiv ℝ roundH x v = 2 * dot x v := by
  have hd : DifferentiableAt ℝ roundH x := (Bridge.roundH_contDiff.differentiable (by simp)) x
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (fderiv ℝ roundH x v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => roundH (x + t • v)) (2 * dot x v) 0 := by
    have e : (fun t : ℝ => roundH (x + t • v)) =
        fun t => roundH x + 2 * t * dot x v + t ^ 2 * roundH v := funext (roundH_line x v)
    rw [e]
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dot x v)).const_add (roundH x)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (roundH v))
    exact this.congr_deriv (by simp)
  exact h1.unique h2

/-- The gradient of the round Hamiltonian. -/
private lemma grad_round (x : V 1) : grad roundH x = (2 : ℝ) • x := by
  ext k
  rw [grad, fderiv_roundH, dot_four]
  fin_cases k <;> simp

private lemma liouville_smul_right (x v : V 1) (c : ℝ) : liouville x (c • v) = c * liouville x v := by
  rw [liouville, liouville, omega0, omega0, dot_four, dot_four]; simp; ring

private lemma liouville_j0 (x : V 1) : liouville x (j0 x) = roundH x / 2 := by
  rw [liouville, omega0, roundH, dot_j0_j0]

private lemma reeb_round {x : V 1} (hx : roundH x = 1) : reeb roundH x = (2 : ℝ) • j0 x := by
  have hl : liouville x (hamVF roundH x) = 1 := by
    rw [hamVF, grad_round, j0_smul, liouville_smul_right, liouville_j0, hx]; norm_num
  rw [reeb, hl, hamVF, grad_round, j0_smul, inv_one, one_smul]

/-- **The symplectization structure of the round sphere is `j0`.** -/
private theorem jtilde_round {y : V 1} (hy : y ≠ 0) : Jtilde roundH roundJ y = roundJ y := by
  obtain ⟨hr, hx⟩ := scaleToS_round hy
  have hp : proj roundH y = scaleToS roundH y • y := rfl
  ext1 v
  simp only [Jtilde, hp, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, roundJ_apply]
  generalize scaleToS roundH y = r at hr hx ⊢
  rw [reeb_round hx]
  simp only [j0_sub, j0_smul, j0_j0]
  have hr0 : r ≠ 0 := hr.ne'
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, j0_smul]
  field_simp
  ring

end

end FiniteEnergyPlane

-- ===== HD2 =====

/-!
# Holomorphic disks in the round sphere, part 2: compatibility and unitary frames

* `roundJ` is a compatible complex structure on the contact planes of the round sphere.
* For `c ∈ S³`, the unitary map `Uc c (w₁, w₂) = w₁ v + w₂ c` (with `v = (-w̄₂(c), w̄₁(c))`) sends
  `p₀ = (0,0,1,0)` to `c`, commutes with `j0`, preserves the norm and the Liouville form.
-/

open Set Filter Topology Metric
open scoped ContDiff Real

namespace FiniteEnergyPlane

noncomputable section

private lemma dot_comm' (u v : V 1) : dot u v = dot v u := by rw [dot_four, dot_four]; ring

private lemma dot_j0_right (u v : V 1) : dot u (j0 v) = -dot (j0 u) v := by
  rw [dot_four, dot_four]; simp [j0_apply_one]; ring

private lemma omega0_apply (u v : V 1) : omega0 u v = dot (j0 u) v := rfl

private lemma isInXi_round {x v : V 1} :
    IsInXi roundH x v ↔ dot (j0 x) v = 0 ∧ dot x v = 0 := by
  unfold IsInXi liouville
  rw [fderiv_roundH, omega0_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

private lemma roundJ_contDiff : ContDiff ℝ ∞ roundJ := contDiff_const

private lemma dot_self_pos {v : V 1} (hv : v ≠ 0) : 0 < dot v v := by
  have := Bridge.roundH_pos hv; exact this

/-- **`roundJ` is a compatible complex structure on `ξ`.** -/
private theorem roundJ_compatible : IsCompatibleXiStructure roundH roundJ := by
  refine ⟨roundJ_contDiff, fun x _ v w hv hw => ?_⟩
  rw [isInXi_round] at hv hw
  simp only [roundJ_apply]
  refine ⟨?_, j0_j0 v, fun hv0 => ?_, ?_⟩
  · rw [isInXi_round, dot_j0_j0, dot_j0_right]; exact ⟨hv.2, by rw [hv.1]; ring⟩
  · rw [omega0_apply, dot_j0_j0]; exact dot_self_pos hv0
  · rw [omega0_apply, omega0_apply, dot_four, dot_four]; simp [j0_apply_one]; ring

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-! ### Values of a holomorphic disk in the round case -/

/-- The complex linear functional with real part `dot q`. -/
private noncomputable def lamR (q : V 1) : V 1 →L[ℝ] ℝ :=
  ∑ k, (q k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (1 + 1)) => ℝ) k

private lemma lamR_apply (q v : V 1) : lamR q v = dot q v := by
  simp [lamR, dot]

private noncomputable def lamC (q : V 1) : V 1 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (lamR q) -
    Complex.I • (Complex.ofRealCLM.comp ((lamR q).comp (roundJ 0)))

private lemma lamC_apply (q v : V 1) : lamC q v = (dot q v : ℂ) - Complex.I * (dot q (j0 v) : ℂ) := by
  simp [lamC, lamR_apply, roundJ_apply]

private lemma lamC_re (q v : V 1) : (lamC q v).re = dot q v := by
  rw [lamC_apply]; simp

private lemma lamC_j0 (q v : V 1) : lamC q (j0 v) = Complex.I * lamC q v := by
  have h : dot q (-v) = -dot q v := by rw [dot_four, dot_four]; simp; ring
  rw [lamC_apply, lamC_apply, j0_j0, h]
  push_cast
  linear_combination (dot q (j0 v) : ℂ) * Complex.I_mul_I

private lemma round_diff (q : V 1) {u : ℂ → V 1} (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) :
    DifferentiableOn ℂ (fun z => lamC q (u z)) (ball 0 1) := by
  intro z hz
  obtain ⟨hd, hb⟩ := hhol z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [differentiableAt_complex_iff_differentiableAt_real]
  have hf : HasFDerivAt (fun z => lamC q (u z)) ((lamC q).comp (fderiv ℝ u z)) z :=
    (lamC q).hasFDerivAt.comp z hd.hasFDerivAt
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [JHolomorphic.dbarJ, jtilde_round (hne z (ball_subset_closedBall hz)), roundJ_apply] at hb
  have h1 : fderiv ℝ u z 1 = -j0 (fderiv ℝ u z Complex.I) := eq_neg_of_add_eq_zero_left hb
  rw [h1, map_neg, lamC_j0]
  linear_combination (lamC q (fderiv ℝ u z Complex.I)) * Complex.I_mul_I

private lemma round_dcl (q : V 1) {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) :
    DiffContOnCl ℂ (fun z => lamC q (u z)) (ball 0 1) := by
  refine ⟨round_diff q hne hhol, ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact (lamC q).continuous.comp_continuousOn hs.continuousOn

/-- Minimum principle for `dot q ∘ u`. -/
private lemma round_min (q : V 1) {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) (m : ℝ)
    (hm : ∀ z ∈ sphere (0 : ℂ) 1, m ≤ dot q (u z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ dot q (u z) := by
  intro z hz
  have hd : DiffContOnCl ℂ (fun z => Complex.exp (-(lamC q (u z)))) (ball 0 1) :=
    Complex.differentiable_exp.comp_diffContOnCl (round_dcl q hs hne hhol).neg
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (C := Real.exp (-m)) isBounded_ball hd
    (fun w hw => by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      rw [Complex.norm_exp, Complex.neg_re, lamC_re]
      exact Real.exp_le_exp.2 (neg_le_neg (hm w hw)))
    (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hz)
  rw [Complex.norm_exp, Complex.neg_re, lamC_re, Real.exp_le_exp] at h
  linarith

private lemma dot_single (k : Fin (2 * (1 + 1))) (s : ℝ) (v : V 1) :
    dot (Pi.single k s) v = s * v k := by
  simp [dot, Pi.single_apply]

private lemma round_bound {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ sphere (0 : ℂ) 1, ‖u z‖ ≤ B) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B := by
  intro z hz
  refine (pi_norm_le_iff_of_nonneg hB0).2 fun k => ?_
  have hk : ∀ w ∈ sphere (0 : ℂ) 1, |u w k| ≤ B := fun w hw =>
    (norm_le_pi_norm (u w) k).trans (hB w hw)
  have h1 := round_min (Pi.single k 1) hs hne hhol (-B)
    (fun w hw => by rw [dot_single, one_mul]; exact (abs_le.1 (hk w hw)).1) z hz
  have h2 := round_min (Pi.single k (-1)) hs hne hhol (-B)
    (fun w hw => by rw [dot_single]; linarith [(abs_le.1 (hk w hw)).2]) z hz
  rw [dot_single] at h1 h2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- Cauchy estimate. -/
private lemma round_cauchy {u : ℂ → V 1} (hs : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) u) (B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ u z‖ * (1 - ‖z‖) ≤ 4 * B := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set r : ℝ := (1 - ‖z‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hsub : closedBall z r ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have := norm_add_le (w - z) z
    rw [sub_add_cancel] at this
    rw [hr] at hw; linarith
  have key : ∀ k, ∀ w : ℂ, |fderiv ℝ u z w k| ≤ 2 * B / r * ‖w‖ := by
    intro k w
    set q : V 1 := Pi.single k 1 with hq
    have hfd : DifferentiableAt ℂ (fun z => lamC q (u z)) z :=
      (round_diff q hne hhol).differentiableAt (isOpen_ball.mem_nhds hz)
    have hd : DiffContOnCl ℂ (fun z => lamC q (u z)) (ball z r) :=
      ((round_diff q hne hhol).mono hsub).diffContOnCl_ball Subset.rfl
    have hbd : ∀ w ∈ sphere z r, ‖lamC q (u w)‖ ≤ 2 * B := by
      intro w hw
      have hu := hB w (ball_subset_closedBall (hsub (sphere_subset_closedBall hw)))
      have h1 : |u w k| ≤ B := (norm_le_pi_norm (u w) k).trans hu
      have h2 : |j0 (u w) k| ≤ B := by
        have := fun i => (norm_le_pi_norm (u w) i).trans hu
        simp only [Real.norm_eq_abs] at this
        fin_cases k <;> simp only [j0_apply_one] <;> simp [abs_neg, this]
      rw [lamC_apply, hq, dot_single, dot_single, one_mul, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      simp only [Real.norm_eq_abs]; linarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd hbd
    have hud := (hhol z hz).1
    have hf : HasFDerivAt (fun z => lamC q (u z)) ((lamC q).comp (fderiv ℝ u z)) z :=
      (lamC q).hasFDerivAt.comp z hud.hasFDerivAt
    have hf2 := hfd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (hf.unique hf2)
    simp at he
    have h3 : fderiv ℝ u z w k = (lamC q (fderiv ℝ u z w)).re := by
      rw [lamC_re, hq, dot_single, one_mul]
    rw [h3, he]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have h4 : ‖fderiv ℝ u z‖ ≤ 2 * B / r :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => key k w
  have h5 : 1 - ‖z‖ = 2 * r := by rw [hr]; ring
  rw [h5]
  calc ‖fderiv ℝ u z‖ * (2 * r) ≤ 2 * B / r * (2 * r) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 4 * B := by field_simp; ring

/-- `gradNorm` is controlled by the derivative on compact sets avoiding `0`. -/
private lemma gradNorm_le_mul (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (Q : Set (V 1)) (hQ : IsCompact Q) (hQ0 : (0 : V 1) ∉ Q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : ℂ → V 1) (z : ℂ), DifferentiableAt ℝ u z → u z ∈ Q →
      gradNorm H u z ≤ A * ‖fderiv ℝ u z‖ := by
  obtain ⟨-, hp, ha, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hO : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hQO : Q ⊆ {y : V 1 | y ≠ 0} := fun y hy h => hQ0 (h ▸ hy)
  obtain ⟨A₁, hA₁⟩ := hQ.exists_bound_of_continuousOn
    ((ha.continuousOn_fderiv_of_isOpen hO (by simp)).mono hQO)
  obtain ⟨A₂, hA₂⟩ := hQ.exists_bound_of_continuousOn
    ((hp.continuousOn_fderiv_of_isOpen hO (by simp)).mono hQO)
  refine ⟨max A₁ 0 + max A₂ 0, by positivity, fun u z hu hz => ?_⟩
  have h1 : HasFDerivAt (fun z => aCoord H (u z)) ((fderiv ℝ (aCoord H) (u z)).comp
      (fderiv ℝ u z)) z :=
    (((ha.contDiffAt (hO.mem_nhds (hQO hz))).differentiableAt (by simp)).hasFDerivAt).comp z
      hu.hasFDerivAt
  have h2 : HasFDerivAt (fun z => proj H (u z)) ((fderiv ℝ (proj H) (u z)).comp
      (fderiv ℝ u z)) z :=
    (((hp.contDiffAt (hO.mem_nhds (hQO hz))).differentiableAt (by simp)).hasFDerivAt).comp z
      hu.hasFDerivAt
  rw [gradNorm, h1.fderiv, h2.fderiv, add_mul]
  exact add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hA₁ _ hz).trans (le_max_left _ _)) (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hA₂ _ hz).trans (le_max_left _ _)) (norm_nonneg _)))

/-! ### Boundary loops -/

private lemma liouville_charField (e : ℂ → V 1) (z : ℂ) (a : ℝ) :
    liouville (e z) (fderiv ℝ e z (a • charField e z)) = 0 := by
  have h : a • charField e z = (a * liouville (e z) (dt e z)) • (1 : ℂ) +
      (a * -liouville (e z) (ds e z)) • Complex.I := by
    apply Complex.ext <;> simp [charField]
  have hadd : ∀ x v w : V 1, liouville x (v + w) = liouville x v + liouville x w := by
    intro x v w
    rw [liouville, liouville, liouville, omega0, omega0, omega0, dot_four, dot_four, dot_four]
    simp; ring
  rw [h, map_add, map_smul, map_smul, hadd, liouville_smul_right, liouville_smul_right]
  simp only [ds, dt]; ring

private lemma loop_mem_Omega (e : ℂ → V 1) (K Ω : Set ℂ)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (C : ℝ → ℂ) (hC : ContDiff ℝ 1 C) (hCK : ∀ s, C s ∈ K)
    (hpos : ∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) (s : ℝ) : C s ∈ Ω := by
  by_contra h
  obtain ⟨a, ha⟩ := htan C hCK (hC.differentiable (by simp)) s h
  have := hpos s
  rw [ha, liouville_charField] at this
  exact lt_irrefl _ this

private lemma loop_locInj (e : ℂ → V 1) (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (g : ℂ → ℝ)
    (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (C : ℝ → ℂ) (hC : ContDiff ℝ 1 C) (hCΩ : ∀ s, C s ∈ Ω)
    (hpos : ∀ s, 0 < liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s))) (t : ℝ) :
    ∃ ε > 0, InjOn (fun s => Θ (C s)) (ball t ε) := by
  have hcont : Continuous fun s => Θ (C s) := hΘ.continuousOn.comp_continuous hC.continuous hCΩ
  set a : ℝ → ℝ := fun s => g (C s) * liouville (e (C s)) (fderiv ℝ e (C s) (deriv C s)) with ha
  have ha0 : ∀ s, 0 < a s := fun s => mul_pos (hΘ' _ (hCΩ s)).2.1 (hpos s)
  have hder : ∀ s, HasDerivAt (fun s => Θ (C s)) ((a s : ℂ) * Complex.I * Θ (C s)) s := by
    intro s
    have h1 : HasFDerivAt Θ (fderiv ℝ Θ (C s)) (C s) :=
      ((hΘ.contDiffAt (hΩ.mem_nhds (hCΩ s))).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s ((hC.differentiable (by simp)) s).hasDerivAt
    rwa [(hΘ' _ (hCΩ s)).2.2] at h2
  set b : ℂ := starRingEnd ℂ (Θ (C t)) with hb
  have hre : ∀ᶠ s in 𝓝 t, 0 < (b * Θ (C s)).re := by
    have hc : Continuous fun s => (b * Θ (C s)).re :=
      Complex.continuous_re.comp (continuous_const.mul hcont)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simp only
    rw [hb, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      (hΘ' _ (hCΩ t)).1]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hre
  refine ⟨ε, hε, ?_⟩
  have hder2 : ∀ s, HasDerivAt (fun s => (b * Θ (C s)).im) (a s * (b * Θ (C s)).re) s := by
    intro s
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((hder s).const_mul b)
    refine h.congr_deriv ?_
    simp only [Complex.imCLM_apply]
    rw [show b * ((a s : ℂ) * Complex.I * Θ (C s)) =
      (a s : ℂ) * (Complex.I * (b * Θ (C s))) by ring, Complex.im_ofReal_mul]
    simp
  have hmono : StrictMonoOn (fun s => (b * Θ (C s)).im) (ball t ε) := by
    refine strictMonoOn_of_deriv_pos (convex_ball t ε)
      (fun s _ => (hder2 s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hder2 s).deriv]
    exact mul_pos (ha0 s) (hball s (interior_subset hs))
  intro x hx y hy hxy
  exact hmono.injOn hx hy (by simp only at hxy ⊢; rw [hxy])

/-- Post-composition with a map continuous on an open neighbourhood of a compact set. -/
private lemma unif_comp_open {ι X : Type*} {l : Filter ι} {S : Set X} {f : ι → X → ℂ} {f₀ : X → ℂ}
    (h : TendstoUniformlyOn f f₀ l S) {Q Ω : Set ℂ} (hQ : IsCompact Q) (hΩ : IsOpen Ω)
    (hQΩ : Q ⊆ Ω) (hf₀ : ∀ x ∈ S, f₀ x ∈ Q) {Θ : ℂ → ℂ} (hΘ : ContinuousOn Θ Ω) :
    TendstoUniformlyOn (fun i x => Θ (f i x)) (fun x => Θ (f₀ x)) l S := by
  obtain ⟨δ, hδ, hsub⟩ := hQ.exists_cthickening_subset_open hΩ hQΩ
  have hT : IsCompact (cthickening δ Q) := hQ.cthickening
  have hu := hT.uniformContinuousOn_of_continuous (hΘ.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hu ε hε
  filter_upwards [h (min η δ) (lt_min hη hδ)] with i hi x hx
  have hd := hi x hx
  refine hη' _ (self_subset_cthickening _ (hf₀ x hx)) _ ?_ (hd.trans_le (min_le_left _ _))
  exact mem_cthickening_of_dist_le _ (f₀ x) δ Q (hf₀ x hx)
    (by rw [dist_comm]; exact (hd.trans_le (min_le_right _ _)).le)

/-- Data of an embedded disk used repeatedly. -/
private lemma disk_data {H : V 1 → ℝ} {J : V 1 → V 1 →L[ℝ] V 1} {e : ℂ → V 1} {z₀ : ℂ} {K : Set ℂ}
    {u : ℂ → V 1} (hu : IsEmbeddedHoloDisk H J e z₀ K u) :
    ContDiffOn ℝ ∞ u (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u ∧
      (∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K) ∧
      ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u z₁ ≠ u z₂ := by
  obtain ⟨⟨-, hsm, hne, hhol, -, c, hbd⟩, hinj, -⟩ := hu
  simp only [Finset.coe_empty, sdiff_empty] at hsm hne hhol hinj
  refine ⟨hsm, hne, hhol, fun z hz => ?_, 0, by simp, 1 / 2,
    by simp [mem_ball_zero_iff]; norm_num, fun h => ?_⟩
  · rw [← pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]
    exact ⟨_, (hbd.1 _).1, (hbd.1 _).2.symm⟩
  · have := hinj (by simp) (by simp [mem_closedBall_zero_iff]; norm_num) h
    norm_num at this

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private lemma crs_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ℕ → X →L[ℝ] Y} {L₀ : X →L[ℝ] Y} {x : ℕ → X}
    {x₀ : X} (hL : Tendsto L atTop (𝓝 L₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => L k (x k)) atTop (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := Y)).continuous.tendsto (L₀, x₀)).comp
    (hL.prodMk_nhds hx)

/-- A loop close to a loop of winding number `k`. -/
private lemma crs_wind_near {f g : ℝ → ℂ} {k : ℤ} (hg : HasLoopWind g k) (hf : Continuous f)
    (hper : Function.Periodic f 1) (h : ∀ t, ‖g t - f t‖ < ‖g t‖) : HasLoopWind f k := by
  refine hasLoopWind_of_re_conj_mul_pos hg hf hper fun t => ?_
  have h3 := h t
  generalize g t = x at h3 ⊢
  generalize f t = y at h3 ⊢
  have h4 : ‖x - y‖ ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h4
  simp only [Complex.sub_re, Complex.sub_im] at h4
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg y.re, mul_self_nonneg y.im]

private lemma crs_wind_const {a : ℂ} (h : HasLoopWind (fun _ => a) 1) : False := by
  obtain ⟨-, -, h0, θ, hθ, hexp, h1⟩ := h
  have h2 : θ 1 = θ 0 + 2 * π := by push_cast at h1; linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hθ.continuousOn
    (show θ 0 + π ∈ Set.Icc (θ 0) (θ 1) by
      rw [h2]; constructor <;> linarith [Real.pi_pos])
  have h3 := hexp t
  have h4 := hexp 0
  simp only at h3 h4
  have h5 : a = -a := by
    conv_lhs => rw [h3, ht]
    conv_rhs => rw [h4]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  exact h0 0 (self_eq_neg.1 h5)

private theorem crs_main (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ) (hz₀ : z₀ ∉ K)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ ν, IsEmbeddedHoloDisk roundH roundJ e z₀ K (u ν))
    (hc : ∀ ν, HasDiskBoundary e z₀ K (u ν) (c ν)) (hcΘ : ∀ ν, HasLoopWind (fun t => Θ (c ν t)) 1)
    (hc' : ∀ ν, Θ (c ν 0) = θ₁ ∧ Θ (c ν (1 / 4)) = θ₂ ∧ Θ (c ν (1 / 2)) = θ₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      TendstoCInftyLocWithin (fun ν => u (φ ν)) v (closedBall 0 1) ∅ ∧
      IsEmbeddedHoloDisk roundH roundJ e z₀ (K ∩ Ω) v := by
  have hH := Bridge.roundH_starShaped
  have hJ := roundJ_compatible
  have hinj : Set.InjOn e K := he.2.2.2.1.mono hKρ
  have hec : Continuous e := he.1.continuous
  obtain ⟨Q, hQ, hQ0, M, hQM⟩ := exists_gradNorm_le_of_isEmbeddedHoloDisk_round e ρ he K hK hKρ hK₀ p hp z₀ Ω hΩ Θ g hΘ hΘ' htan
    θ₁ θ₂ θ₃ h₁₂ h₂₃ h₁₃
  have hval := fun ν => (hQM (u ν) (c ν) (hu ν) (hc ν) (hcΘ ν) (hc' ν).1 (hc' ν).2.1 (hc' ν).2.2).1
  have hgr := fun ν => (hQM (u ν) (c ν) (hu ν) (hc ν) (hcΘ ν) (hc' ν).1 (hc' ν).2.1 (hc' ν).2.2).2
  have hs := fun ν => (disk_data (hu ν)).1
  have hhol := fun ν => (disk_data (hu ν)).2.2.1
  have hbd := fun ν => (disk_data (hu ν)).2.2.2.1
  -- the subsequence
  have hbounds := exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le roundH hH roundJ
    hJ e ρ he K hK hKρ hK₀ Set.univ isOpen_univ u (fun k => by simpa using hs k)
    (fun k => by simpa using hhol k) (fun k => by simpa using hbd k)
    (fun q _ hq => ⟨Q, hQ, hQ0, fun k z hz => hval k z (hq hz).1⟩)
    (fun q _ _ => ⟨M, fun k z hz => hgr k z hz.2⟩)
  obtain ⟨φ, hφ, v, hv, hconv0⟩ := exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
    (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, by simp⟩) Set.univ isOpen_univ u
    (fun k => by simpa using hs k) (fun q hq hqc m => hbounds q hqc hq m)
  have hconv : TendstoCInftyLocWithin (fun ν => u (φ ν)) v (closedBall 0 1) ∅ :=
    fun q hq hqc m => hconv0 q (fun z hz => ⟨(hq hz).1, trivial⟩) hqc m
  rw [Set.inter_univ] at hv
  have hpt : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun ν => u (φ ν) z) atTop (𝓝 (v z)) :=
    fun z hz => pd_pointwise hconv ⟨hz, by simp⟩
  have hv0 : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0 := fun z hz h => hQ0 (by
    rw [← h]
    exact hQ.isClosed.mem_of_tendsto (hpt z hz) (Eventually.of_forall fun ν => hval _ z hz))
  -- the limit equation
  have hint := pd_interior hconv
  have hvhol : JHolomorphic.IsJHolomorphicOn (Jtilde roundH roundJ) (ball 0 1) v := by
    intro z hz
    refine ⟨(hv.contDiffAt (closedBall_mem_nhds_of_mem hz)).differentiableAt (by simp), ?_⟩
    obtain ⟨-, h1⟩ := pd_conv_pointwise hint (z := z) ⟨hz, by simp⟩
    have hzc := ball_subset_closedBall hz
    rw [JHolomorphic.dbarJ, jtilde_round (hv0 z hzc)]
    have h2 : Tendsto (fun k => JHolomorphic.dbarJ (Jtilde roundH roundJ) (u (φ k)) z) atTop
        (𝓝 (fderiv ℝ v z 1 + roundJ (v z) (fderiv ℝ v z Complex.I))) := by
      have : ∀ k, JHolomorphic.dbarJ (Jtilde roundH roundJ) (u (φ k)) z =
          fderiv ℝ (u (φ k)) z 1 + roundJ 0 (fderiv ℝ (u (φ k)) z Complex.I) := fun k => by
        rw [JHolomorphic.dbarJ, jtilde_round ((disk_data (hu (φ k))).2.1 z hzc)]; rfl
      simp only [this]
      exact (crs_clm h1 tendsto_const_nhds).add
        (crs_clm tendsto_const_nhds (crs_clm h1 tendsto_const_nhds))
    simp only [fun k => (hhol (φ k) z hz).2] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  -- the limit loop
  have hloop : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (pd_loop_norm t).le
  have hmem : ∀ t, ∃ x ∈ K, e x = v (ccwLoop 1 t) := fun t =>
    (hK.image hec).isClosed.mem_of_tendsto (hpt _ (hloop t)) (Eventually.of_forall fun n =>
      ⟨c (φ n) t, ((hc _).1 t).1, ((hc _).1 t).2.symm⟩)
  choose C hCK hCe using hmem
  have hvl : Continuous fun t => v (ccwLoop 1 t) :=
    (hv.comp_contDiff pd_loop_contDiff hloop).continuous
  have hCc : Continuous C := by
    rw [continuous_iff_continuousAt]
    intro t
    refine tendsto_of_tendsto_comp_of_injOn_isCompact hK hec.continuousOn hinj hCK (hCK t) ?_
    simp only [hCe]
    exact hvl.tendsto t
  have hper : Function.Periodic C 1 := fun t =>
    hinj (hCK _) (hCK _) (by rw [hCe, hCe, pd_loop_periodic t])
  have hsph : TendstoUniformlyOn (fun ν => u (φ ν)) v atTop (sphere (0 : ℂ) 1) :=
    pd_unif hconv (fun z hz => ⟨sphere_subset_closedBall hz, by simp⟩) (isCompact_sphere 0 1)
  have hCu : TendstoUniformlyOn (fun ν t => c (φ ν) t) C atTop Set.univ := by
    refine tendstoUniformlyOn_comp_of_injOn (E := fun z : ℂ => z) hK hec.continuousOn hinj
      continuousOn_id (fun i x _ => ((hc _).1 x).1) (fun x _ => hCK x) ?_
    rw [Metric.tendstoUniformlyOn_iff] at hsph ⊢
    intro ε hε
    filter_upwards [hsph ε hε] with n hn t _
    rw [hCe, ← ((hc _).1 t).2]
    exact hn _ (mem_sphere_zero_iff_norm.2 (pd_loop_norm t))
  have hCwind : HasLoopWind (fun t => C t - z₀) 1 := by
    have hKne : K.Nonempty := ⟨_, hCK 0⟩
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hCu (infDist z₀ K)
      ((hK.isClosed.notMem_iff_infDist_pos hKne).1 hz₀)).exists
    refine crs_wind_near (hc (φ n)).2 (hCc.sub continuous_const)
      (fun t => by simp only [hper t]) fun t => ?_
    have h1 := hn t trivial
    have h2 : infDist z₀ K ≤ ‖c (φ n) t - z₀‖ := by
      rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem ((hc _).1 t).1
    rw [dist_comm, dist_eq_norm] at h1
    rw [show c (φ n) t - z₀ - (C t - z₀) = c (φ n) t - C t by ring]
    linarith
  have hvb : HasDiskBoundary e z₀ K v C := ⟨fun t => ⟨hCK t, (hCe t).symm⟩, hCwind⟩
  have hvs : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K := fun z hz => by
    rw [← pd_loop_surj (mem_sphere_zero_iff_norm.1 hz)]; exact ⟨_, hCK _, hCe _⟩
  -- the limit is not constant
  have hvnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, v z₁ ≠ v z₂ := by
    by_contra hcon
    push Not at hcon
    have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, v z = v 0 := by
      have h : Set.EqOn v (fun _ => v 0) (closure (ball (0 : ℂ) 1)) :=
        Set.EqOn.of_subset_closure (s := ball (0 : ℂ) 1) (t := closure (ball (0 : ℂ) 1))
          (fun z hz => hcon z hz 0 (by simp))
          (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hv.continuousOn) continuousOn_const
          subset_closure Set.Subset.rfl
      rwa [closure_ball (0 : ℂ) one_ne_zero] at h
    have hCconst : ∀ t, C t = C 0 := fun t => hinj (hCK _) (hCK _) (by
      rw [hCe, hCe, hcl _ (hloop _), hcl _ (hloop _)])
    simp only [hCconst] at hCwind
    exact crs_wind_const hCwind
  obtain ⟨C', hC'1, -, -, -, hC'pos, hC'u⟩ := exists_transverse_boundary_curve roundH hH roundJ hJ
    e ρ he K hK hKρ v hv hv0 hvhol hvs hvnc
  obtain rfl : C = C' := hC'u C hvb.1
  have hCO := loop_mem_Omega e K Ω htan C hC'1 hCK hC'pos
  have hΘC : Continuous fun t => Θ (C t) := hΘ.continuousOn.comp_continuous hCc hCO
  have hrange : IsCompact (Set.range C) := by
    have : Set.range C = C '' Set.Icc 0 1 := by
      have := hper.image_Icc one_pos 0
      rw [zero_add] at this; exact this.symm
    rw [this]; exact isCompact_Icc.image hCc
  have hΘu := unif_comp_open hCu hrange hΩ (by rintro _ ⟨t, rfl⟩; exact hCO t)
    (fun x _ => ⟨x, rfl⟩) hΘ.continuousOn
  have hΘ1 : ∀ t, ‖Θ (C t)‖ = 1 := fun t => (hΘ' _ (hCO t)).1
  have hΘwind : HasLoopWind (fun t => Θ (C t)) 1 := by
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hΘu (1 / 2) (by norm_num)).exists
    refine crs_wind_near (hcΘ (φ n)) hΘC (fun t => by simp only [hper t]) fun t => ?_
    have h1 := hn t trivial
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (Θ (C t)) (Θ (c (φ n) t))
    rw [hΘ1] at h2
    rw [norm_sub_rev]; linarith
  have hΘinj := injOn_Ico_of_hasLoopWind_one _ hΘwind hΘ1
    (loop_locInj e Ω hΩ Θ g hΘ hΘ' C hC'1 hCO hC'pos)
  have hCinj : Set.InjOn C (Set.Ico 0 1) := fun x hx y hy h => hΘinj hx hy (by simp only [h])
  have hvE : energy roundH (ball 0 1 \ ((∅ : Finset ℂ) : Set ℂ)) v < ⊤ := by
    refine (energy_le_loopAction_of_aCoord_eq_zero roundH hH roundJ hJ ∅ (by simp) v
      (by simpa using hv) (by simpa using hv0) (by simpa using hvhol) (fun z hz => ?_)
      (by simp)).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨x, hx, hxe⟩ := hvs z hz
    rw [← hxe]
    exact aCoord_eq_zero_of_mem_energySurface roundH hH _ (he.2.2.1 (hKρ hx))
  have hvD : ∀ A : Set ℂ, HasDiskBoundary e z₀ A v C → IsDiskCurve roundH roundJ e z₀ A ∅ v :=
    fun A hA => ⟨by simp, by simpa using hv, by simpa using hv0, by simpa using hvhol, hvE, C, hA⟩
  have hemb := isEmbeddedHoloDisk_of_tendstoCInftyLocWithin roundH hH roundJ hJ e ρ he z₀ K hKρ (fun ν => u (φ ν))
    (fun ν => hu _) v (hvD K hvb) hconv C hvb hCinj
  exact ⟨φ, hφ, v, hconv, hvD _ ⟨fun t => ⟨⟨hCK t, hCO t⟩, (hvb.1 t).2⟩, hCwind⟩, hemb.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ) (hz₀ : z₀ ∉ K)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩρ : Ω ⊆ ball 0 ρ) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ ν, IsEmbeddedHoloDisk roundH roundJ e z₀ K (u ν))
    (hc : ∀ ν, HasDiskBoundary e z₀ K (u ν) (c ν)) (hcΘ : ∀ ν, HasLoopWind (fun t => Θ (c ν t)) 1)
    (hc' : ∀ ν, Θ (c ν 0) = θ₁ ∧ Θ (c ν (1 / 4)) = θ₂ ∧ Θ (c ν (1 / 2)) = θ₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      TendstoCInftyLocWithin (fun ν => u (φ ν)) v (closedBall 0 1) ∅ ∧
      IsEmbeddedHoloDisk roundH roundJ e z₀ (K ∩ Ω) v :=
  crs_main e ρ he K hK hKρ hK₀ p hp z₀ hz₀ Ω hΩ Θ g hΘ hΘ' htan θ₁ θ₂ θ₃ h₁₂ h₂₃ h₁₃ u c hu hc hcΘ hc'

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer (1993), Proposition 34, for the round sphere with the standard complex structure. Let `e` embed the disk
of radius `ρ` into the round sphere, let `K` be a compact set in that disk on which the characteristic field has no zero and whose
image lies in an open half-space not containing the origin, and let `z₀ ∉ K`. Let `Ω` be open with a smooth map `Θ` to the unit circle whose
differential is a positive multiple of `e*λ₀`, and suppose that every differentiable curve in `K` is tangent to the
characteristic field wherever it is not in `Ω`. Consider embedded holomorphic disks with boundary
loops `c ν` in `K`, winding once around `z₀`, with `Θ ∘ c ν` of degree `1`, and with `Θ(c ν(0))`, `Θ(c ν(1/4))` and `Θ(c ν(1/2))` equal to
three fixed distinct values. A subsequence converges in `C^∞` on the closed disk to an embedded
holomorphic disk with boundary loop in `K ∩ Ω`, winding once around `z₀`. -/
theorem exists_subseq_tendsto_disk_round (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ) (hz₀ : z₀ ∉ K)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩρ : Ω ⊆ ball 0 ρ) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ ν, IsEmbeddedHoloDisk roundH roundJ e z₀ K (u ν))
    (hc : ∀ ν, HasDiskBoundary e z₀ K (u ν) (c ν)) (hcΘ : ∀ ν, HasLoopWind (fun t => Θ (c ν t)) 1)
    (hc' : ∀ ν, Θ (c ν 0) = θ₁ ∧ Θ (c ν (1 / 4)) = θ₂ ∧ Θ (c ν (1 / 2)) = θ₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      TendstoCInftyLocWithin (fun ν => u (φ ν)) v (closedBall 0 1) ∅ ∧
      IsEmbeddedHoloDisk roundH roundJ e z₀ (K ∩ Ω) v := by
  first
  | exact _root_.solution e ρ he K hK hKρ hK₀ p hp z₀ hz₀ Ω hΩ hΩρ Θ g hΘ hΘ' htan θ₁ θ₂ θ₃ h₁₂ h₂₃ h₁₃ u c hu hc hcΘ hc'
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
