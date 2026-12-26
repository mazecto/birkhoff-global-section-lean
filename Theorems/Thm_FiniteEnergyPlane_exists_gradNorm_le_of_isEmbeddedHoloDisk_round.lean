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
import Theorems.Thm_FiniteEnergyPlane_exists_halfPlane_limit_of_gradNorm_le
import Theorems.Thm_FiniteEnergyPlane_exists_halfPlane_rescaling_of_boundary_scale
import Theorems.Thm_FiniteEnergyPlane_exists_disk_of_halfPlane
import Theorems.Thm_FiniteEnergyPlane_tendstoUniformlyOn_comp_of_injOn
import Theorems.Thm_FiniteEnergyPlane_exists_eq_of_locallyInjective_circleLoop
import Theorems.Thm_FiniteEnergyPlane_false_of_circleLoops_concentrate
import Theorems.Thm_FiniteEnergyPlane_energy_le_area_ball
import Theorems.Thm_FiniteEnergyPlane_injOn_Ico_of_hasLoopWind_one
import Theorems.Thm_FiniteEnergyPlane_exists_blowup_points_within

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

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The ball area is finite. -/
private theorem area_ball_lt_top (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (r : ℝ) :
    ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) < ⊤ := by
  have hc : Continuous fun z => omega0 (ds e z) (dt e z) := by
    have h1 : Continuous (fderiv ℝ e) := he.continuous_fderiv (by simp)
    have h2 : Continuous (ds e) := h1.clm_apply continuous_const
    have h3 : Continuous (dt e) := h1.clm_apply continuous_const
    have h : (fun z => omega0 (ds e z) (dt e z)) = fun z => -ds e z 1 * dt e z 0 +
        ds e z 0 * dt e z 1 + -ds e z 3 * dt e z 2 + ds e z 2 * dt e z 3 := by
      funext z; rw [omega0, dot_four]; simp [j0_apply_one]
    rw [h]
    have h2' := fun k => (continuous_apply k).comp h2
    have h3' := fun k => (continuous_apply k).comp h3
    exact ((((h2' 1).neg.mul (h3' 0)).add ((h2' 0).mul (h3' 1))).add
      ((h2' 3).neg.mul (h3' 2))).add ((h2' 2).mul (h3' 3))
  exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
    ball_subset_closedBall).lintegral_lt_top

private theorem crs_no_blowup (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (hemb : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hKch : ∀ z ∈ K, charField e z ≠ 0)
    (z₀ : ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (gΘ : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < gΘ z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((gΘ z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (q₁ q₂ q₃ : ℂ) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hcΘ : ∀ k, HasLoopWind (fun t => Θ (c k t)) 1)
    (hc' : ∀ k, Θ (c k 0) = q₁ ∧ Θ (c k (1 / 4)) = q₂ ∧ Θ (c k (1 / 2)) = q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (D : ℝ) (hD : ∀ k, (1 - ‖ζ k‖) * R k ≤ D) : False := by
  classical
  obtain ⟨r, hrρ, hKr⟩ := exists_lt_subset_ball hK.isClosed hKρ
  set A : ℝ≥0∞ := ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (omega0 (ds e z) (dt e z)) with hA
  have hecont : Continuous e := hemb.1.continuous
  have heinjK : InjOn e K := hemb.2.2.2.1.mono hKρ
  have hdisk : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, u k z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (u k) ∧
      energy H (ball 0 1) (u k) ≤ A := by
    intro k
    obtain ⟨hsm, hne, hhol, -, -⟩ := disk_data (hu k)
    refine ⟨hsm, hne, hhol, ?_⟩
    refine energy_le_area_ball H hH J hJ e ρ hemb r hrρ z₀ (u k) ⟨?_, (hu k).2⟩
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := (hu k).1
    exact ⟨h1, h2, h3, h4, h5, c k,
      fun t => ⟨ball_subset_closedBall (hKr ((hc k).1 t).1), ((hc k).1 t).2⟩, (hc k).2⟩
  have hbK : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1, u k z ∈ e '' K := fun k => (disk_data (hu k)).2.2.2.1
  have hnc : ∀ k, ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u k z₁ ≠ u k z₂ := fun k =>
    (disk_data (hu k)).2.2.2.2
  -- the boundary curves are `C¹` and transverse
  have hcB : ∀ k, ContDiff ℝ 1 (c k) ∧ Function.Periodic (c k) 1 := by
    intro k
    obtain ⟨hd, hn0, hhol, -⟩ := hdisk k
    obtain ⟨C, hC1, hCp, -, -, -, huniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ hemb K
      hK hKρ (u k) hd hn0 hhol (hbK k) (hnc k)
    have : c k = C := huniq (c k) fun s => (hc k).1 s
    rw [this]; exact ⟨hC1, hCp⟩
  have hctr : ∀ k t, 0 < liouville (e (c k t)) (fderiv ℝ e (c k t) (deriv (c k) t)) := by
    intro k t
    obtain ⟨hd, hn0, hhol, -⟩ := hdisk k
    obtain ⟨C, -, -, -, -, hpos, huniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ hemb K
      hK hKρ (u k) hd hn0 hhol (hbK k) (hnc k)
    have : c k = C := huniq (c k) fun s => (hc k).1 s
    rw [this]; exact hpos t
  -- the loops on the circle
  have hcK : ∀ k t, c k t ∈ K := fun k t => ((hc k).1 t).1
  have hcO : ∀ k t, c k t ∈ Ω := fun k =>
    loop_mem_Omega e K Ω htan (c k) (hcB k).1 (hcK k) (hctr k)
  set γ : ℕ → ℝ → ℂ := fun k t => Θ (c k t) with hγdef
  have hγc : ∀ k, Continuous (γ k) := fun k => (hcΘ k).1
  have hγ1 : ∀ k t, ‖γ k t‖ = 1 := fun k t => (hΘ' _ (hcO k t)).1
  have hγp : ∀ k, Function.Periodic (γ k) 1 := fun k => (hcΘ k).2.1
  have hγi : ∀ k, InjOn (γ k) (Ico 0 1) := fun k =>
    injOn_Ico_of_hasLoopWind_one _ (hcΘ k) (hγ1 k)
      (loop_locInj e Ω hΩ Θ gΘ hΘ hΘ' (c k) (hcB k).1 (hcO k) (hctr k))
  -- shifting the sequence
  have hεR' : ∀ᶠ k in atTop, max (D + 2) 1 ≤ ε k * R k := hεR.eventually_ge_atTop _
  have hε1 : ∀ᶠ k in atTop, ε k ≤ 1 := hε0.eventually (ge_mem_nhds one_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hεR'.and hε1)
  have hRpos : ∀ k, N₀ ≤ k → 0 < R k := by
    intro k hk
    have h1 := le_trans (le_max_right _ _) (hN₀ k hk).1
    have h2 := hε k
    by_contra hc'
    push_neg at hc'
    have : ε k * R k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le hc'
    linarith
  have hRge : ∀ k, N₀ ≤ k → ε k * R k ≤ R k := by
    intro k hk
    have := hRpos k hk
    nlinarith [(hN₀ k hk).2]
  have hD0 : 0 ≤ D := by
    have h1 := hD N₀
    have h2 := hRpos N₀ le_rfl
    have h3 := mem_closedBall_zero_iff.1 (hζ N₀)
    nlinarith
  -- rescaling
  have hres : ∀ j : ℕ, ∃ t : ℝ, ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} v ∧
      energy H {z | 0 < z.im} v ≤ energy H (ball 0 1) (u (j + N₀)) ∧
      (∀ x : ℝ, v x = u (j + N₀) (ccwLoop 1 (t + Real.arctan (x / (2 * R (j + N₀))) / π))) ∧
      (∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε (j + N₀) * R (j + N₀) - D → gradNorm H v z ≤ 2) ∧
      ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ 2 * (1 + D) ∧ 1 ≤ 8 * gradNorm H v w := by
    intro j
    have hk : N₀ ≤ j + N₀ := Nat.le_add_left _ _
    obtain ⟨hd, hn0, hhol, -⟩ := hdisk (j + N₀)
    refine exists_halfPlane_rescaling_of_boundary_scale H hH J hJ (u (j + N₀)) hd hn0 hhol
      (ζ (j + N₀)) (hζ _) (R (j + N₀)) (ε (j + N₀)) D hD0 ?_ (hD _) (hloc _) (p (j + N₀))
      (hp _).1 (hp _).2 (hpR _)
    linarith [le_trans (le_max_left _ _) (hN₀ _ hk).1, hRge _ hk]
  choose t v hvs hv0 hvhol hvE hvb hvgrad wp hwim hwn hwg using hres
  set ρk : ℕ → ℝ := fun j => ε (j + N₀) * R (j + N₀) - D with hρk
  have hρt : Tendsto ρk atTop atTop := by
    have h := tendsto_atTop_add_const_right _ (-D) (hεR.comp (tendsto_add_atTop_nat N₀))
    refine h.congr fun j => ?_
    simp only [hρk, Function.comp]; ring
  have hFin : A < ⊤ := area_ball_lt_top e hemb.1 r
  -- the half-plane limit
  obtain ⟨φ, hφ, w, hws, hw0, hwhol, hwE, hwb, -, hwnc, -, hconvQ⟩ :=
    exists_halfPlane_limit_of_gradNorm_le H hH J hJ e ρ hemb K hK hKρ hKch v ρk hρt
      (fun j => (hvs j).mono fun z hz => hz.1) (fun j z hz _ => hv0 j z hz)
      (fun j z hz => hvhol j z hz.1)
      (fun j x _ => by rw [hvb j x]; exact ⟨_, ((hc _).1 _).1, ((hc _).1 _).2.symm⟩)
      (A).toReal
      (fun j => by
        rw [ENNReal.ofReal_toReal hFin.ne]
        exact ((iSup₂_mono fun _ _ => lintegral_mono_set fun z hz => hz.1).trans
          (hvE j)).trans (hdisk _).2.2.2)
      (fun j z hz hzr => hvgrad j z hz hzr.le) (2 * (1 + D)) wp (fun j => ⟨hwim j, hwn j⟩)
      (1 / 8) (by norm_num) (fun j => by linarith [hwg j])
  -- closing up the limit
  obtain ⟨V', hV's, hV'0, hV'hol, hV'b, hV'nc, hV'w⟩ :=
    exists_disk_of_halfPlane H hH J hJ e ρ hemb K hK hKρ hKch w hws hw0 hwhol
      (lt_of_le_of_lt hwE ENNReal.ofReal_lt_top) hwb hwnc
  obtain ⟨C₀, hC₀1, hC₀p, hC₀K, hC₀e, hC₀pos, -⟩ :=
    exists_transverse_boundary_curve H hH J hJ e ρ hemb K hK hKρ V' hV's hV'0 hV'hol hV'b hV'nc
  -- the limit loop
  set σ : ℝ → ℝ := fun x => 1 / 2 + Real.arctan x / π with hσ
  have hσc : Continuous σ := continuous_const.add (Real.continuous_arctan.div_const _)
  have hσm : StrictMono σ := fun x y h => by
    simp only [hσ]
    have := Real.arctan_strictMono h
    have := Real.pi_pos
    linarith [div_lt_div_of_pos_right ‹Real.arctan x < Real.arctan y› Real.pi_pos]
  set g : ℝ → ℂ := fun x => Θ (C₀ (σ x)) with hgdef
  have hC₀O : ∀ s, C₀ s ∈ Ω := loop_mem_Omega e K Ω htan C₀ hC₀1 hC₀K hC₀pos
  have hEC : Continuous fun s => Θ (C₀ s) := hΘ.continuousOn.comp_continuous hC₀1.continuous hC₀O
  have hgc : Continuous g := hEC.comp hσc
  have hEC1 : ∀ s, ‖Θ (C₀ s)‖ = 1 := fun s => (hΘ' _ (hC₀O s)).1
  have hEClo := loop_locInj e Ω hΩ Θ gΘ hΘ hΘ' C₀ hC₀1 hC₀O hC₀pos
  have hgl : ∀ x, ∃ δ > 0, InjOn g (ball x δ) := by
    intro x
    obtain ⟨η, hη, hinj⟩ := hEClo (σ x)
    obtain ⟨δ, hδ, hδη⟩ := Metric.continuous_iff.1 hσc x η hη
    refine ⟨δ, hδ, fun y₁ hy₁ y₂ hy₂ h => hσm.injective ?_⟩
    exact hinj (hδη y₁ hy₁) (hδη y₂ hy₂) h
  -- surjectivity off one point
  have hsurj := exists_eq_of_locallyInjective_circleLoop (fun s => Θ (C₀ s)) hEC
    (fun s => by simp only; rw [hC₀p s]) hEC1 hEClo
  have hgs : ∀ y : ℂ, ‖y‖ = 1 → y ≠ Θ (C₀ 0) → ∃ x, g x = y := by
    intro y hy hy0
    obtain ⟨s, hs⟩ := hsurj y hy
    set s' := Int.fract s with hs'
    have hEs' : Θ (C₀ s') = y := by
      rw [hs', Int.fract, ← hs]
      have := hC₀p.sub_int_mul_eq (x := s) ⌊s⌋
      rw [mul_one] at this
      rw [this]
    have h0 : 0 ≤ s' := Int.fract_nonneg s
    have h1 : s' < 1 := Int.fract_lt_one s
    have hne : s' ≠ 0 := fun h => hy0 (by rw [← hEs', h])
    have hpos : 0 < s' := lt_of_le_of_ne h0 (Ne.symm hne)
    refine ⟨Real.tan (π * (s' - 1 / 2)), ?_⟩
    have hp := Real.pi_pos
    have harc : Real.arctan (Real.tan (π * (s' - 1 / 2))) = π * (s' - 1 / 2) :=
      Real.arctan_tan (by nlinarith) (by nlinarith)
    simp only [hgdef, hσ]
    rw [harc, show 1 / 2 + π * (s' - 1 / 2) / π = s' by field_simp; ring]
    exact hEs'
  -- the reparametrizations
  set τ : ℕ → ℝ → ℝ := fun i x =>
    t (φ i) + Real.arctan (x / (2 * R (φ i + N₀))) / π with hτdef
  have hτc : ∀ i, Continuous (τ i) := fun i =>
    continuous_const.add ((Real.continuous_arctan.comp (continuous_id.div_const _)).div_const _)
  have hRt : Tendsto (fun i => R (φ i + N₀)) atTop atTop := by
    have h1 : Tendsto (fun i => ε (φ i + N₀) * R (φ i + N₀)) atTop atTop :=
      hεR.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
    exact tendsto_atTop_mono (fun i => hRge _ (Nat.le_add_left _ _)) h1
  have hτ : ∀ L δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ x ∈ Icc (-L) L, |τ i x - τ i 0| < δ := by
    intro L δ hδ
    obtain ⟨η, hη, hηa⟩ := Metric.continuous_iff.1 Real.continuous_arctan 0 (δ * π)
      (mul_pos hδ Real.pi_pos)
    have hev := hRt.eventually_gt_atTop ((|L| + 1) / η)
    filter_upwards [hev, hRt.eventually_gt_atTop 0] with i hi hi0 x hx
    simp only [hτdef, zero_div, Real.arctan_zero, add_zero, add_sub_cancel_left]
    have hxL : |x| ≤ |L| := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, le_abs_self L, neg_abs_le L]
    have hsmall : dist (x / (2 * R (φ i + N₀))) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * R (φ i + N₀)),
        div_lt_iff₀ (by linarith)]
      have : (|L| + 1) < η * R (φ i + N₀) := by
        rw [div_lt_iff₀ hη] at hi; linarith
      nlinarith
    have h := hηa _ hsmall
    rw [Real.dist_eq, Real.arctan_zero, sub_zero] at h
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    exact h
  -- convergence of the reparametrized loops
  have hconv : ∀ L : ℝ, TendstoUniformlyOn (fun i x => γ (φ i + N₀) (τ i x)) g atTop
      (Icc (-L) L) := by
    intro L
    have hQ : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (-L) L) :=
      isCompact_Icc.image Complex.continuous_ofReal
    have hQH : (fun x : ℝ => (x : ℂ)) '' Icc (-L) L ⊆ {z : ℂ | 0 ≤ z.im} := by
      rintro _ ⟨x, -, rfl⟩; simp
    have h1 := (hconvQ _ hQH hQ).comp (fun x : ℝ => (x : ℂ))
    have h2 : TendstoUniformlyOn (fun i (x : ℝ) => v (φ i) (x : ℂ)) (fun x : ℝ => w x) atTop
        (Icc (-L) L) :=
      h1.mono fun x hx => ⟨x, hx, rfl⟩
    have h3 : TendstoUniformlyOn (fun i x => e (c (φ i + N₀) (τ i x)))
        (fun x => e (C₀ (σ x))) atTop (Icc (-L) L) := by
      refine (h2.congr (Eventually.of_forall fun i x _ => ?_)).congr_right fun x _ => ?_
      · simp only
        rw [hvb (φ i) x, ((hc _).1 _).2]
      · simp only
        rw [hV'w x, hC₀e]
    have h4 : TendstoUniformlyOn (fun i x => c (φ i + N₀) (τ i x)) (fun x => C₀ (σ x)) atTop
        (Icc (-L) L) :=
      tendstoUniformlyOn_comp_of_injOn (E := fun z : ℂ => z) hK hecont.continuousOn heinjK
        continuousOn_id (fun i x _ => hcK _ _) (fun x _ => hC₀K _) h3
    refine unif_comp_open h4 (Q := (fun x => C₀ (σ x)) '' Icc (-L) L)
      (isCompact_Icc.image (hC₀1.continuous.comp hσc)) hΩ ?_ (fun x hx => ⟨x, hx, rfl⟩)
      hΘ.continuousOn
    rintro _ ⟨x, -, rfl⟩; exact hC₀O _
  exact false_of_circleLoops_concentrate (fun i => γ (φ i + N₀)) (fun i => hγc _)
    (fun i => hγ1 _) (fun i => hγp _) (fun i => hγi _) q₁ q₂ q₃ h₁₂ h₂₃ h₁₃
    (fun i => (hc' _).1) (fun i => (hc' _).2.1) (fun i => (hc' _).2.2) τ hτc hτ g hgc
    (fun x => hEC1 _) hgl (Θ (C₀ 0)) hgs hconv

/-- Uniform bounds for embedded holomorphic disks in the round case. -/
private theorem crs_bounds
    (e : ℂ → V 1) (ρ : ℝ) (hemb : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hKch : ∀ z ∈ K, charField e z ≠ 0)
    (p₀ : V 1) (hp₀ : ∀ z ∈ K, 0 < dot p₀ (e z)) (z₀ : ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (gΘ : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < gΘ z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((gΘ z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (q₁ q₂ q₃ : ℂ) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    : ∃ Q : Set (V 1), IsCompact Q ∧ (0 : V 1) ∉ Q ∧ ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ),
      IsEmbeddedHoloDisk roundH roundJ e z₀ K u → HasDiskBoundary e z₀ K u c →
      HasLoopWind (fun t => Θ (c t)) 1 → Θ (c 0) = q₁ → Θ (c (1 / 4)) = q₂ → Θ (c (1 / 2)) = q₃ →
      (∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ Q) ∧ ∀ z ∈ ball (0 : ℂ) 1, gradNorm roundH u z ≤ M := by
  classical
  have hecont : Continuous e := hemb.1.continuous
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hecont.continuousOn
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hdotc : Continuous fun y : V 1 => dot p₀ y := by
    simpa only [← lamR_apply] using (lamR p₀).continuous
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ z ∈ K, m ≤ dot p₀ (e z) := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h (hdotc.comp hecont).continuousOn
      exact ⟨_, hp₀ x hx, fun z hz => hmin hz⟩
  set Q : Set (V 1) := closedBall 0 B ∩ {y | m ≤ dot p₀ y} with hQdef
  have hQc : IsCompact Q := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hdotc)
  have hQ0 : (0 : V 1) ∉ Q := fun h => by
    have h1 : m ≤ dot p₀ 0 := h.2
    rw [dot_four] at h1; simp at h1; linarith
  have hval : ∀ u : ℂ → V 1, IsEmbeddedHoloDisk roundH roundJ e z₀ K u →
      ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ Q := by
    intro u hu z hz
    obtain ⟨hs, hne, hhol, hb, -⟩ := disk_data hu
    refine ⟨mem_closedBall_zero_iff.2 (round_bound hs hne hhol B hB0 (fun w hw => ?_) z hz),
      round_min p₀ hs hne hhol m (fun w hw => ?_) z hz⟩
    · obtain ⟨x, hx, hxe⟩ := hb w hw
      rw [← hxe]; exact (hB₀ x hx).trans (le_max_left _ _)
    · obtain ⟨x, hx, hxe⟩ := hb w hw
      rw [← hxe]; exact hm x hx
  obtain ⟨A, hA0, hA⟩ := gradNorm_le_mul roundH Bridge.roundH_starShaped roundJ roundJ_compatible
    Q hQc hQ0
  refine ⟨Q, hQc, hQ0, ?_⟩
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ k : ℕ, ∃ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk roundH roundJ e z₀ K u ∧
      HasDiskBoundary e z₀ K u c ∧ HasLoopWind (fun t => Θ (c t)) 1 ∧ (Θ (c 0) = q₁ ∧
      Θ (c (1 / 4)) = q₂ ∧ Θ (c (1 / 2)) = q₃) ∧ ∃ z ∈ ball (0 : ℂ) 1, (k : ℝ) < gradNorm roundH u z := by
    intro k
    obtain ⟨u, c, h1, h2, h3, h4, h5, h6, h7⟩ := hcon k
    exact ⟨u, c, h1, h2, h3, ⟨h4, h5, h6⟩, h7 (hval u h1)⟩
  choose u c hu hc hcΘ hc' z hz2' hz using hcon'
  have hz2 : ∀ k, ‖z k‖ < 1 := fun k => mem_ball_zero_iff.1 (hz2' k)
  set D₁ : Set ℂ := closedBall (0 : ℂ) 1 with hD₁
  obtain ⟨-, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn roundH Bridge.roundH_starShaped roundJ roundJ_compatible
  have hud : UniqueDiffOn ℝ D₁ :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, by simp⟩)
  have hus : ∀ k, ContDiffOn ℝ ∞ (u k) D₁ := fun k => by
    have h := (hu k).1.2.1
    simpa [hD₁] using h
  have hu0 : ∀ k, ∀ y ∈ D₁, u k y ≠ 0 := fun k y hy => (hu k).1.2.2.1 y (by simpa [hD₁] using hy)
  set G : ℕ → ℂ → ℝ := fun k x => ‖fderivWithin ℝ (fun z => aCoord roundH (u k z)) D₁ x‖ +
    ‖fderivWithin ℝ (fun z => proj roundH (u k z)) D₁ x‖ with hGdef
  have hGc : ∀ k, ContinuousOn (G k) D₁ := fun k =>
    ((haCs.comp (hus k) (fun z hz => hu0 k z hz)).continuousOn_fderivWithin hud (by simp)).norm.add
      ((hprojs.comp (hus k) (fun z hz => hu0 k z hz)).continuousOn_fderivWithin hud (by simp)).norm
  have hG0 : ∀ k x, 0 ≤ G k x := fun k x => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGeq : ∀ k, ∀ x ∈ ball (0 : ℂ) 1, G k x = gradNorm roundH (u k) x := by
    intro k x hx
    have hn : D₁ ∈ 𝓝 x := Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
    simp only [hGdef, gradNorm, fderivWithin_of_mem_nhds hn]
  have hzb : ∀ k, z k ∈ ball (0 : ℂ) 1 := fun k => mem_ball_zero_iff.2 (hz2 k)
  have hzD₁ : ∀ k, z k ∈ D₁ := fun k => ball_subset_closedBall (hzb k)
  have hFc : ∀ k : ℕ, IsClosed ((fun _ : ℕ => D₁) k) := fun _ => isClosed_closedBall
  have hgc : ∀ k, ContinuousOn (G k) (closedBall (z k) 1 ∩ (fun _ : ℕ => D₁) k) := fun k =>
    (hGc k).mono Set.inter_subset_right
  have hGz : ∀ k, G k (z k) = gradNorm roundH (u k) (z k) := fun k => hGeq k _ (hzb k)
  have hpos : ∀ k, 0 < G k (z k) := fun k => by
    rw [hGz]; exact lt_of_le_of_lt (Nat.cast_nonneg k) (hz k)
  have hblow : Tendsto (fun k => G k (z k)) atTop atTop := by
    simp only [hGz]
    exact tendsto_atTop_mono (fun k => (hz k).le) tendsto_natCast_atTop_atTop
  obtain ⟨ζ, ε, hε, hε0, hεR, hzζ, hRpos, hζΩ, -, hdbl⟩ :=
    exists_blowup_points_within G (fun _ => D₁) z 1 one_pos hFc hzD₁ hgc hG0 hpos hblow
  set R : ℕ → ℝ := fun k => G k (ζ k) with hRdef
  -- the local doubling bound, read on the open disk
  have hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm roundH (u k) y ≤ 2 * R k := by
    intro k y hy hyd
    rw [← hGeq k y hy]
    exact hdbl k y ⟨by rw [mem_closedBall, dist_eq_norm]; exact hyd, ball_subset_closedBall hy⟩
  -- interior points of definite gradient next to `ζ k`
  have hcont : ∀ k, ∃ δ > 0, ∀ y ∈ D₁, dist y (ζ k) < δ → R k / 2 < G k y := by
    intro k
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hGc k _ (hζΩ k)) (R k / 2)
      (by have := hRpos k; simp only [hRdef] at this ⊢; linarith)
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    have := h hy hyd
    rw [Real.dist_eq, abs_lt] at this
    simp only [hRdef] at this ⊢
    linarith [this.1]
  choose δ hδ hδG using hcont
  set η : ℕ → ℝ := fun k => min (min (δ k / 2) (1 / R k)) 1 with hη
  have hηpos : ∀ k, 0 < η k := fun k =>
    lt_min (lt_min (by linarith [hδ k]) (one_div_pos.2 (hRpos k))) one_pos
  have hη1 : ∀ k, η k ≤ 1 := fun k => min_le_right _ _
  set p : ℕ → ℂ := fun k => ((1 - η k : ℝ) : ℂ) * ζ k with hpdef
  have hζn : ∀ k, ‖ζ k‖ ≤ 1 := fun k => mem_closedBall_zero_iff.1 (hζΩ k)
  have hpζ : ∀ k, ‖p k - ζ k‖ ≤ η k := by
    intro k
    have : p k - ζ k = ((-η k : ℝ) : ℂ) * ζ k := by
      simp only [hpdef]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hηpos k)]
    exact mul_le_of_le_one_right (hηpos k).le (hζn k)
  have hpb : ∀ k, p k ∈ ball (0 : ℂ) 1 := by
    intro k
    rw [mem_ball_zero_iff, hpdef]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hη1 k])]
    calc (1 - η k) * ‖ζ k‖ ≤ (1 - η k) * 1 :=
          mul_le_mul_of_nonneg_left (hζn k) (by linarith [hη1 k])
      _ < 1 := by linarith [hηpos k]
  have hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1 := by
    intro k
    refine ⟨hpb k, ?_⟩
    have h1 : η k ≤ 1 / R k := (min_le_left _ _).trans (min_le_right _ _)
    have hR := hRpos k
    calc ‖p k - ζ k‖ * R k ≤ η k * R k := mul_le_mul_of_nonneg_right (hpζ k) hR.le
      _ ≤ 1 / R k * R k := mul_le_mul_of_nonneg_right h1 hR.le
      _ = 1 := by rw [one_div, inv_mul_cancel₀ hR.ne']
  have hpR : ∀ k, R k ≤ 2 * gradNorm roundH (u k) (p k) := by
    intro k
    rw [← hGeq k _ (hpb k)]
    have hd : dist (p k) (ζ k) < δ k := by
      rw [dist_eq_norm]
      have := (min_le_left _ _ : min (δ k / 2) (1 / R k) ≤ δ k / 2)
      have h2 : η k ≤ δ k / 2 := (min_le_left _ _).trans this
      linarith [hpζ k, hδ k]
    have := hδG k (p k) (ball_subset_closedBall (hpb k)) hd
    linarith
  have hD : ∀ k, (1 - ‖ζ k‖) * R k ≤ A * (4 * B) := by
    intro k
    rcases (hζn k).lt_or_eq with h | h
    · have hzb' : ζ k ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h
      obtain ⟨hs, hne, hhol, -, -⟩ := disk_data (hu k)
      have h1 := hA (u k) (ζ k) (hhol _ hzb').1 (hval _ (hu k) _ (hζΩ k))
      have h2 := round_cauchy hs hne hhol B hB0 (fun w hw =>
        mem_closedBall_zero_iff.1 (hval _ (hu k) w hw).1) (ζ k) hzb'
      have h3 : R k = gradNorm roundH (u k) (ζ k) := hGeq k _ hzb'
      rw [h3]
      calc (1 - ‖ζ k‖) * gradNorm roundH (u k) (ζ k)
          ≤ (1 - ‖ζ k‖) * (A * ‖fderiv ℝ (u k) (ζ k)‖) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = A * (‖fderiv ℝ (u k) (ζ k)‖ * (1 - ‖ζ k‖)) := by ring
        _ ≤ A * (4 * B) := mul_le_mul_of_nonneg_left h2 hA0
    · rw [h]; simp only [sub_self, zero_mul]; positivity
  exact crs_no_blowup roundH Bridge.roundH_starShaped roundJ roundJ_compatible e ρ hemb K hK hKρ
    hKch z₀ Ω hΩ Θ gΘ hΘ hΘ' htan q₁ q₂ q₃ h₁₂ h₂₃ h₁₃ u c hu hc hcΘ hc' ζ hζΩ R ε hε hε0 hεR hloc
    p hp hpR (A * (4 * B)) hD

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃) :
    ∃ Q : Set (V 1), IsCompact Q ∧ (0 : V 1) ∉ Q ∧ ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ),
      IsEmbeddedHoloDisk roundH roundJ e z₀ K u → HasDiskBoundary e z₀ K u c →
      HasLoopWind (fun t => Θ (c t)) 1 → Θ (c 0) = θ₁ → Θ (c (1 / 4)) = θ₂ → Θ (c (1 / 2)) = θ₃ →
      (∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ Q) ∧ ∀ z ∈ ball (0 : ℂ) 1, gradNorm roundH u z ≤ M :=
  crs_bounds e ρ he K hK hKρ hK₀ p hp z₀ Ω hΩ Θ g hΘ hΘ' htan θ₁ θ₂ θ₃ h₁₂ h₂₃ h₁₃

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform bounds in the round sphere. Let `e` embed the disk of radius `ρ` into the round sphere, let `K` be a compact set in that
disk on which the characteristic field has no zero and whose image lies in an open half-space not containing the origin. Let `Ω` be
open with a smooth map `Θ` to the unit circle whose differential is a positive multiple of `e*λ₀`, and suppose that every
differentiable curve in `K` is tangent to the characteristic field wherever it is not in `Ω`. Fix three distinct values. Then all embedded
holomorphic disks `u` with boundary loop `c` in `K`, with `Θ ∘ c` of degree `1` and with `Θ(c(0))`, `Θ(c(1/4))`, `Θ(c(1/2))`
equal to the three values, map into one compact set that misses `0`, and their gradients are uniformly bounded. -/
theorem exists_gradNorm_le_of_isEmbeddedHoloDisk_round (e : ℂ → V 1) (ρ : ℝ)
    (he : IsEmbeddedDisk roundH e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (p : V 1) (hp : ∀ z ∈ K, 0 < dot p (e z)) (z₀ : ℂ)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (Θ : ℂ → ℂ) (g : ℂ → ℝ) (hΘ : ContDiffOn ℝ ∞ Θ Ω)
    (hΘ' : ∀ z ∈ Ω, ‖Θ z‖ = 1 ∧ 0 < g z ∧ ∀ w : ℂ, fderiv ℝ Θ z w =
      ((g z * liouville (e z) (fderiv ℝ e z w) : ℝ) : ℂ) * Complex.I * Θ z)
    (htan : ∀ c : ℝ → ℂ, (∀ t, c t ∈ K) → Differentiable ℝ c → ∀ t, c t ∉ Ω →
      ∃ a : ℝ, deriv c t = a • charField e (c t))
    (θ₁ θ₂ θ₃ : ℂ) (h₁₂ : θ₁ ≠ θ₂) (h₂₃ : θ₂ ≠ θ₃) (h₁₃ : θ₁ ≠ θ₃) :
    ∃ Q : Set (V 1), IsCompact Q ∧ (0 : V 1) ∉ Q ∧ ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ),
      IsEmbeddedHoloDisk roundH roundJ e z₀ K u → HasDiskBoundary e z₀ K u c →
      HasLoopWind (fun t => Θ (c t)) 1 → Θ (c 0) = θ₁ → Θ (c (1 / 4)) = θ₂ → Θ (c (1 / 2)) = θ₃ →
      (∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ Q) ∧ ∀ z ∈ ball (0 : ℂ) 1, gradNorm roundH u z ≤ M := by
  first
  | exact _root_.solution e ρ he K hK hKρ hK₀ p hp z₀ Ω hΩ Θ g hΘ hΘ' htan θ₁ θ₂ θ₃ h₁₂ h₂₃ h₁₃
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
