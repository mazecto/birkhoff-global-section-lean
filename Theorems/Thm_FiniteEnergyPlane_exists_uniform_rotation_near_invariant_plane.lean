import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Theorems.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded
import Definitions.Def_FiniteEnergyPlane_Setting
import Definitions.Def_FiniteEnergyPlane_Compactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Definitions.Def_HryniewiczCriterion_GlobalSection
import Theorems.Thm_FiniteEnergyPlane_hadamard_integral_fderiv
import Definitions.Def_FiniteEnergyPlane_OpenBook

section


set_option autoImplicit false

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
section inv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
end inv
section flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- the flow of a bounded, globally Lipschitz smooth field -/
private theorem ob_flow {X : E → E} (hX : ContDiff ℝ ∞ X) {K : ℝ≥0} (hK : LipschitzWith K X) {B : ℝ} (hB : ∀ y, ‖X y‖ ≤ B) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧ (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ t, γ t = Φ t (γ 0) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  choose Φ' hΦ hu using fun x => existsUnique_integralCurve_of_lipschitzWith_of_bounded hK hB x
  have huniq : ∀ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) → ∀ t, γ t = Φ' (γ 0) t := fun γ hγ t =>
    congrFun (hu (γ 0) γ ⟨rfl, hγ⟩) t
  have hbound : ∀ x y t, dist (Φ' x t) (Φ' y t) ≤ dist x y * Real.exp (K * |t|) := by
    have hpos : ∀ (Z : E → E) (_ : LipschitzWith K Z) (γ δ : ℝ → E), (∀ t, HasDerivAt γ (Z (γ t)) t) →
        (∀ t, HasDerivAt δ (Z (δ t)) t) → ∀ t ≥ 0, dist (γ t) (δ t) ≤ dist (γ 0) (δ 0) * Real.exp (K * t) := by
      intro Z hZ γ δ h1 h2 t ht
      have := dist_le_of_trajectories_ODE (v := fun _ => Z) (K := K) (a := 0) (b := t) (δ := dist (γ 0) (δ 0)) (fun _ => hZ)
        (fun s _ => (h1 s).continuousAt.continuousWithinAt) (fun s _ => (h1 s).hasDerivWithinAt)
        (fun s _ => (h2 s).continuousAt.continuousWithinAt) (fun s _ => (h2 s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
      simpa using this
    intro x y t
    rcases le_total 0 t with ht | ht
    · have := hpos X hK _ _ (hΦ x).2 (hΦ y).2 t ht
      rw [(hΦ x).1, (hΦ y).1] at this
      rwa [abs_of_nonneg ht]
    · have hn : ∀ z s, HasDerivAt (fun s => Φ' z (-s)) ((fun w => -X w) (Φ' z (-s))) s := fun z s => by
        exact (((hΦ z).2 (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have := hpos (fun w => -X w) hK.neg _ _ (hn x) (hn y) (-t) (by linarith)
      simp only [neg_neg, neg_zero] at this
      rw [(hΦ x).1, (hΦ y).1] at this
      rwa [abs_of_nonpos ht]
  have hc : Continuous (fun p : ℝ × E => Φ' p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun p : ℝ × E => dist p.2 x₀ * Real.exp (K * |p.1|) + dist (Φ' x₀ p.1) (Φ' x₀ t₀)) (𝓝 (t₀, x₀))
        (𝓝 (dist x₀ x₀ * Real.exp (K * |t₀|) + dist (Φ' x₀ t₀) (Φ' x₀ t₀))) := by
      have : Continuous (Φ' x₀) := continuous_iff_continuousAt.2 fun t => ((hΦ x₀).2 t).continuousAt
      exact Continuous.tendsto (by fun_prop) (t₀, x₀)
    simp only [dist_self, zero_mul, zero_add] at h1
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h1
    exact (dist_triangle _ (Φ' x₀ p.1) _).trans (add_le_add_left (hbound _ _ _) _)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E => Φ' p.2 p.1) :=
    FlowCalculus.contDiff_complete_solution_family (fun _ => X) (fun t x => Φ' x t) (hX.comp contDiff_snd) hc
      (fun x => (hΦ x).1) fun t x => (hΦ x).2 t
  refine ⟨fun t x => Φ' x t, hs, fun x => (hΦ x).1, fun s t x => ?_, fun t x => (hΦ x).2 t,
    FlowCalculus.smooth_flow_spatial_derivative_injective (fun _ => X) (fun t x => Φ' x t) (hX.comp contDiff_snd) hs
      (fun x => (hΦ x).1) fun t x => (hΦ x).2 t, huniq⟩
  have := huniq (fun s => Φ' x (s + t)) (fun s => ((hΦ x).2 (s + t)).comp_add_const s t) s
  simpa using this.symm

end flow
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- `f` has period `1` in the first two variables -/
private def Per2 {F : Type*} (f : ℝ × ℝ × ℝ → F) : Prop :=
  (∀ t x r, f (t + 1, x, r) = f (t, x, r)) ∧ ∀ t x r, f (t, x + 1, r) = f (t, x, r)

private theorem Per2.int {F : Type*} {f : ℝ × ℝ × ℝ → F} (h : Per2 f) (m n : ℤ) (t x r : ℝ) : f (t + m, x + n, r) = f (t, x, r) := by
  have h1 : Function.Periodic (fun t => f (t, x + n, r)) 1 := fun t => h.1 t _ r
  have h2 : Function.Periodic (fun x => f (t, x, r)) 1 := fun x => h.2 t x r
  have a := h1.int_mul m t
  have b := h2.int_mul n x
  simp only [mul_one] at a b
  rw [a, b]

private theorem Per2.fract {F : Type*} {f : ℝ × ℝ × ℝ → F} (h : Per2 f) (t x r : ℝ) : f (Int.fract t, Int.fract x, r) = f (t, x, r) := by
  have := h.int ⌊t⌋ ⌊x⌋ (Int.fract t) (Int.fract x) r
  rw [Int.fract_add_floor, Int.fract_add_floor] at this
  exact this.symm

/-- a continuous doubly periodic function is bounded over compact ranges of the third variable -/
private theorem Per2.bdd {F : Type*} [SeminormedAddCommGroup F] {f : ℝ × ℝ × ℝ → F} (h : Per2 f) (hf : Continuous f) (R : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ t x r, |r| ≤ R → ‖f (t, x, r)‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -R) (b := R)))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t x r hr => ?_⟩
  rw [← h.fract]
  exact (hB (_, _, _) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, abs_le.1 hr⟩).trans
    (le_max_left _ _)

private theorem Per2.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ × ℝ → F} (h : Per2 f) :
    Per2 (fderiv ℝ f) := by
  constructor
  · intro t x r
    have : (fun p : ℝ × ℝ × ℝ => f (p + (1, 0, 0))) = f := by
      ext ⟨t, x, r⟩; simpa using h.1 t x r
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, x, r)) (1, 0, 0)
    rw [this] at h2
    simpa using h2.symm
  · intro t x r
    have : (fun p : ℝ × ℝ × ℝ => f (p + (0, 1, 0))) = f := by
      ext ⟨t, x, r⟩; simpa using h.2 t x r
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (t, x, r)) (0, 1, 0)
    rw [this] at h2
    simpa using h2.symm

/-- a doubly periodic smooth field with cut-off third variable -/
private theorem Per2.cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ × ℝ → F} (h : Per2 f) (hf : ContDiff ℝ ∞ f)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (h2 : ∀ r, |S r| ≤ 2) {K₀ : ℝ≥0} (hK : LipschitzWith K₀ S) :
    ∃ (K : ℝ≥0) (B : ℝ), LipschitzWith K (fun p : ℝ × ℝ × ℝ => f (p.1, p.2.1, S p.2.2)) ∧ ∀ p : ℝ × ℝ × ℝ, ‖f (p.1, p.2.1, S p.2.2)‖ ≤ B := by
  obtain ⟨B, -, hB⟩ := h.bdd hf.continuous 2
  obtain ⟨D, hD0, hD⟩ := h.fderiv.bdd (hf.continuous_fderiv (by simp)) 2
  have hlip : LipschitzOnWith ⟨D, hD0⟩ f {p : ℝ × ℝ × ℝ | |p.2.2| ≤ 2} := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun p _ => hf.differentiable (by simp) p) (fun p hp => hD p.1 p.2.1 p.2.2 hp) ?_
    have : {p : ℝ × ℝ × ℝ | |p.2.2| ≤ 2} = (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Icc (-2) 2 := by
      ext p; simp [abs_le]
    rw [this]; exact (convex_Icc _ _).linear_preimage _
  have hg : LipschitzWith (max 1 K₀) (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, S p.2.2)) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have a1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have a2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    have a3 : dist p.2.1 q.2.1 ≤ dist p.2 q.2 := by rw [Prod.dist_eq (x := p.2)]; exact le_max_left _ _
    have a4 : dist p.2.2 q.2.2 ≤ dist p.2 q.2 := by rw [Prod.dist_eq (x := p.2)]; exact le_max_right _ _
    have b1 : (1 : ℝ) ≤ ((max 1 K₀ : ℝ≥0) : ℝ) := by exact_mod_cast le_max_left _ _
    have b2 : (K₀ : ℝ) ≤ ((max 1 K₀ : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right _ _
    have b3 := hK.dist_le_mul p.2.2 q.2.2
    have d0 : 0 ≤ dist p q := dist_nonneg
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le (by nlinarith) (max_le (by nlinarith) (b3.trans ?_))
    exact mul_le_mul b2 (a4.trans a2) dist_nonneg (by positivity)
  refine ⟨_, B, (lipschitzOnWith_univ.1 (hlip.comp hg.lipschitzOnWith fun p _ => h2 p.2.2)), fun p => hB _ _ _ (h2 _)⟩

/-- Winding of a doubly periodic field near its invariant torus: if the solutions on `r = 0` gain in `x` at a definite rate,
then so do all solutions of the field cut off near `r = 0`. -/
private theorem ob_gain {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hP : Per2 X) {c : ℝ} (h0 : ∀ t x, (X (t, x, 0)).1 = c ∧ (X (t, x, 0)).2.2 = 0)
    (hpos : ∀ t, 0 < (X (t, 0, 0)).2.1) {ρ C : ℝ} (hρ : 0 < ρ)
    (hgain : ∀ (t₀ : ℝ) (x : ℝ → ℝ), (∀ s, HasDerivAt x (X (t₀ + c * s, x s, 0)).2.1 s) → ∀ s₀ s₁, s₀ ≤ s₁ → ρ * (s₁ - s₀) - C ≤ x s₁ - x s₀)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hS0 : S 0 = 0) (h2 : ∀ r, |S r| ≤ 2) {K₀ : ℝ≥0} (hK : LipschitzWith K₀ S) :
    ∃ ε₀ > 0, ∃ N > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∃ (K : ℝ≥0) (B : ℝ), LipschitzWith K (fun p : ℝ × ℝ × ℝ => X (p.1, p.2.1, ε * S (p.2.2 / ε))) ∧
        ∀ p : ℝ × ℝ × ℝ, ‖X (p.1, p.2.1, ε * S (p.2.2 / ε))‖ ≤ B) ∧
      (∀ t r (n : ℤ), 0 < (X (t, n, ε * S (r / ε))).2.1) ∧
      ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (X ((γ s).1, (γ s).2.1, ε * S ((γ s).2.2 / ε))) s) →
        ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1 := by
  -- the third argument stays in `[-2, 2]`, where `X` is Lipschitz
  obtain ⟨D, hD0, hD⟩ := hP.fderiv.bdd (hX.continuous_fderiv (by simp)) 2
  have hlip : LipschitzOnWith ⟨D, hD0⟩ X {p : ℝ × ℝ × ℝ | |p.2.2| ≤ 2} := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun p _ => hX.differentiable (by simp) p) (fun p hp => hD p.1 p.2.1 p.2.2 hp) ?_
    have : {p : ℝ × ℝ × ℝ | |p.2.2| ≤ 2} = (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Icc (-2) 2 := by
      ext p; simp [abs_le]
    rw [this]; exact (convex_Icc _ _).linear_preimage _
  have hsmall : ∀ t x r, |r| ≤ 2 → ‖X (t, x, r) - X (t, x, 0)‖ ≤ D * |r| := fun t x r hr => by
    have := hlip.dist_le_mul (t, x, r) hr (t, x, 0) (by simp)
    have e : dist ((t, x, r) : ℝ × ℝ × ℝ) (t, x, 0) = |r| := by simp [Prod.dist_eq]
    rw [e, dist_eq_norm] at this
    exact this
  -- the field on the torus
  let Z : ℝ × ℝ → ℝ × ℝ := fun p => (c, (X (p.1, p.2, 0)).2.1)
  have hZ : LipschitzWith ⟨D, hD0⟩ Z := LipschitzWith.of_dist_le_mul fun p q => by
    have := hlip.dist_le_mul (p.1, p.2, 0) (by simp) (q.1, q.2, 0) (by simp)
    have e : dist ((p.1, p.2, 0) : ℝ × ℝ × ℝ) (q.1, q.2, 0) = dist p q := by simp [Prod.dist_eq]
    rw [e] at this
    refine le_trans ?_ this
    rw [Prod.dist_eq (x := Z p), Prod.dist_eq (x := X (p.1, p.2, 0)), Prod.dist_eq (x := (X (p.1, p.2, 0)).2)]
    simp only [Z, dist_self]
    exact max_le (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  have hZs : ContDiff ℝ ∞ Z := contDiff_const.prodMk (contDiff_fst.comp (contDiff_snd.comp (hX.comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))))
  obtain ⟨BZ, -, hBZ⟩ := hP.bdd hX.continuous 0
  have hZB : ∀ p, ‖Z p‖ ≤ BZ := fun p => by
    refine le_trans ?_ (hBZ p.1 p.2 0 (by simp))
    rw [Prod.norm_def (x := Z p), Prod.norm_def (x := X _), Prod.norm_def (x := (X _).2)]
    simp only [Z]
    rw [(h0 p.1 p.2).1]
    exact max_le_max le_rfl (le_max_left _ _)
  obtain ⟨Ψ, -, Ψ0, -, Ψd, -, -⟩ := ob_flow hZs hZ hZB
  -- a lower bound for the crossing speed
  obtain ⟨m, hm, hmb⟩ : ∃ m > 0, ∀ t, m ≤ (X (t, 0, 0)).2.1 := by
    have hc : Continuous fun t => (X (t, 0, 0)).2.1 := continuous_fst.comp (continuous_snd.comp (hX.continuous.comp (by fun_prop)))
    obtain ⟨t₁, -, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn ⟨0, by simp⟩ hc.continuousOn
    refine ⟨_, hpos t₁, fun t => ?_⟩
    have := h ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have e : X (Int.fract t, 0, 0) = X (t, 0, 0) := by
      have := hP.int ⌊t⌋ 0 (Int.fract t) 0 0
      rw [Int.fract_add_floor, Int.cast_zero, add_zero] at this
      exact this.symm
    simp only [mem_setOf_eq, e] at this
    exact this
  set N : ℝ := (|C| + 2) / ρ with hN
  have hN0 : 0 < N := by positivity
  -- admissible perturbation
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ e, 0 ≤ e → e ≤ η → gronwallBound 0 D e N ≤ 1 := by
    have hc : Continuous fun e => gronwallBound 0 D e N := by
      by_cases hD' : D = 0
      · subst hD'; simp only [gronwallBound_K0]; fun_prop
      · simp only [gronwallBound_of_K_ne_0 hD']; fun_prop
    have h1 : gronwallBound 0 D 0 N < 1 := by simp [gronwallBound_ε0]
    have := (hc.tendsto 0).eventually (gt_mem_nhds h1)
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨η / 2, by positivity, fun e he0 he => (h (y := e) ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he0]; linarith
  have hden : 0 < 2 * (D + 1) := by positivity
  refine ⟨min 1 (min (η / (2 * (D + 1))) (m / (4 * (D + 1)))), by positivity, N, hN0, fun ε hε hεle => ?_⟩
  have e1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have e2 : 2 * (D + 1) * ε ≤ η := by
    have := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hden] at this; linarith
  have e3 : 4 * (D + 1) * ε ≤ m := by
    have := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hSε : ∀ r, |ε * S (r / ε)| ≤ 2 * ε := fun r => by
    rw [abs_mul, abs_of_pos hε]; nlinarith [h2 (r / ε)]
  have hSε2 : ∀ r, |ε * S (r / ε)| ≤ 2 := fun r => (hSε r).trans (by linarith)
  have herr : ∀ t x r, ‖X (t, x, ε * S (r / ε)) - X (t, x, 0)‖ ≤ 2 * (D * ε) := fun t x r =>
    (hsmall t x _ (hSε2 r)).trans (by nlinarith [hSε r])
  have hcr : ∀ t x r, |(X (t, x, ε * S (r / ε))).2.1 - (X (t, x, 0)).2.1| ≤ 2 * (D * ε) := fun t x r =>
    ((norm_fst_le (X (t, x, ε * S (r / ε)) - X (t, x, 0)).2).trans (norm_snd_le _)).trans (herr t x r)
  refine ⟨?_, fun t r n => ?_, fun γ hγ s => ?_⟩
  · have hSe : LipschitzWith K₀ fun r => ε * S (r / ε) := LipschitzWith.of_dist_le_mul fun a b => by
      have := hK.dist_le_mul (a / ε) (b / ε)
      rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε] at this
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε]
      calc ε * |S (a / ε) - S (b / ε)| ≤ ε * (K₀ * (|a - b| / ε)) := by gcongr
        _ = K₀ * |a - b| := by field_simp
    exact hP.cut hX (S := fun r => ε * S (r / ε)) (contDiff_const.mul (hS.comp (contDiff_id.div_const ε))) hSε2 hSe
  · have a := hcr t n r
    have b : X (t, n, 0) = X (t, 0, 0) := by simpa using hP.int 0 n t 0 0
    rw [b] at a
    have := (abs_le.1 a).1
    nlinarith [hmb t, mul_nonneg hD0 hε.le]
  · let δ : ℝ → ℝ × ℝ := fun u => Ψ (u - s) ((γ s).1, (γ s).2.1)
    have hδ : ∀ u, HasDerivAt δ (Z (δ u)) u := fun u => (Ψd (u - s) _).comp_sub_const u s
    have hδ0 : δ s = ((γ s).1, (γ s).2.1) := by simp only [δ, sub_self, Ψ0]
    -- the first component moves uniformly
    have h1 : ∀ u, (δ u).1 = (γ s).1 + c * (u - s) := by
      intro u
      have hd : ∀ u, HasDerivAt (fun u => (δ u).1 - c * (u - s)) 0 u := fun u => by
        have := ((hasFDerivAt_fst.comp_hasDerivAt u (hδ u)).sub (((hasDerivAt_id u).sub_const s).const_mul c))
        exact this.congr_deriv (by simp [Z])
      have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) u s
      simp only [hδ0, sub_self, mul_zero, sub_zero] at this
      linarith
    have hg := hgain ((γ s).1 - c * s) (fun u => (δ u).2) (fun u => by
      have := hasFDerivAt_snd.comp_hasDerivAt u (hδ u)
      have e : (γ s).1 - c * s + c * u = (δ u).1 := by rw [h1]; ring
      rw [e]; exact this) s (s + N) (by linarith)
    have hg2 : 2 ≤ (δ (s + N)).2 - (γ s).2.1 := by
      have a : ρ * (s + N - s) = |C| + 2 := by rw [add_sub_cancel_left, hN]; field_simp
      rw [a] at hg
      simp only [hδ0] at hg
      linarith [le_abs_self C]
    -- comparison
    have hcmp := dist_le_of_approx_trajectories_ODE (v := fun _ => Z) (K := ⟨D, hD0⟩) (a := s) (b := s + N) (δ := 0)
      (f := fun u => ((γ u).1, (γ u).2.1)) (g := δ) (εf := 2 * (D * ε)) (εg := 0)
      (f' := fun u => ((X ((γ u).1, (γ u).2.1, ε * S ((γ u).2.2 / ε))).1, (X ((γ u).1, (γ u).2.1, ε * S ((γ u).2.2 / ε))).2.1))
      (g' := fun u => Z (δ u)) (fun _ => hZ)
      (fun u _ => by
        have hc := (hγ u).continuousAt
        exact ((continuousAt_fst.comp hc).prodMk (continuousAt_fst.comp (continuousAt_snd.comp hc))).continuousWithinAt)
      (fun u _ => ((hasFDerivAt_fst.comp_hasDerivAt u (hγ u)).prodMk
        (hasFDerivAt_fst.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u (hγ u)))).hasDerivWithinAt)
      (fun u _ => by
        have := herr (γ u).1 (γ u).2.1 (γ u).2.2
        rw [dist_eq_norm]
        refine le_trans ?_ this
        simp only [Z, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        rw [(h0 _ _).1]
        exact max_le_max le_rfl (le_max_left _ _))
      (fun u _ => (hδ u).continuousAt.continuousWithinAt) (fun u _ => (hδ u).hasDerivWithinAt) (fun u _ => by simp)
      (by simp [hδ0]) (s + N) ⟨by linarith, le_rfl⟩
    rw [add_zero, add_sub_cancel_left] at hcmp
    have h3 := hcmp.trans (hηb _ (by positivity) (by nlinarith))
    have h4 : |(γ (s + N)).2.1 - (δ (s + N)).2| ≤ 1 := by
      refine le_trans ?_ h3
      rw [Prod.dist_eq]; exact le_max_right _ _
    linarith [(abs_le.1 h4).1]

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hX : ContDiff ℝ ∞ X)
    (hP : (∀ t x r, X (t + 1, x, r) = X (t, x, r)) ∧ ∀ t x r, X (t, x + 1, r) = X (t, x, r)) {c : ℝ}
    (h0 : ∀ t x, (X (t, x, 0)).1 = c ∧ (X (t, x, 0)).2.2 = 0)
    (hpos : ∀ t, 0 < (X (t, 0, 0)).2.1) {ρ C : ℝ} (hρ : 0 < ρ)
    (hgain : ∀ (t₀ : ℝ) (x : ℝ → ℝ), (∀ s, HasDerivAt x (X (t₀ + c * s, x s, 0)).2.1 s) →
      ∀ s₀ s₁, s₀ ≤ s₁ → ρ * (s₁ - s₀) - C ≤ x s₁ - x s₀)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hS0 : S 0 = 0) (h2 : ∀ r, |S r| ≤ 2) {K₀ : ℝ≥0}
    (hK : LipschitzWith K₀ S) :
    ∃ ε₀ > 0, ∃ N > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∃ (K : ℝ≥0) (B : ℝ),
        LipschitzWith K (fun p : ℝ × ℝ × ℝ => X (p.1, p.2.1, ε * S (p.2.2 / ε))) ∧
        ∀ p : ℝ × ℝ × ℝ, ‖X (p.1, p.2.1, ε * S (p.2.2 / ε))‖ ≤ B) ∧
      (∀ t r (n : ℤ), 0 < (X (t, n, ε * S (r / ε))).2.1) ∧
      ∀ γ : ℝ → ℝ × ℝ × ℝ,
        (∀ s, HasDerivAt γ (X ((γ s).1, (γ s).2.1, ε * S ((γ s).2.2 / ε))) s) →
        ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1 :=
  ob_gain hX hP h0 hpos hρ hgain hS hS0 h2 hK

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `X` be a smooth vector field on `ℝ³ = {(t, x, r)}`, `1`-periodic in `t` and in `x`, with
`t`-component `c` and zero `r`-component on `{r = 0}` and positive `x`-component on
`{x = 0, r = 0}`. Suppose that along every integral curve in `{r = 0}` the coordinate `x` grows at
linear rate `ρ > 0` up to a constant `C`. Let `S` be smooth, bounded and Lipschitz with `S 0 = 0`.
Then for all small `ε > 0` the field `(t, x, r) ↦ X (t, x, ε S (r / ε))` is bounded and Lipschitz,
has positive `x`-component on every plane `{x = n}`, `n ∈ ℤ`, and along each of its integral curves
`x` increases by at least `1` in a time `N` independent of `ε` and of the curve. -/
theorem exists_uniform_rotation_near_invariant_plane {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hX : ContDiff ℝ ∞ X)
    (hP : (∀ t x r, X (t + 1, x, r) = X (t, x, r)) ∧ ∀ t x r, X (t, x + 1, r) = X (t, x, r)) {c : ℝ}
    (h0 : ∀ t x, (X (t, x, 0)).1 = c ∧ (X (t, x, 0)).2.2 = 0)
    (hpos : ∀ t, 0 < (X (t, 0, 0)).2.1) {ρ C : ℝ} (hρ : 0 < ρ)
    (hgain : ∀ (t₀ : ℝ) (x : ℝ → ℝ), (∀ s, HasDerivAt x (X (t₀ + c * s, x s, 0)).2.1 s) →
      ∀ s₀ s₁, s₀ ≤ s₁ → ρ * (s₁ - s₀) - C ≤ x s₁ - x s₀)
    {S : ℝ → ℝ} (hS : ContDiff ℝ ∞ S) (hS0 : S 0 = 0) (h2 : ∀ r, |S r| ≤ 2) {K₀ : ℝ≥0}
    (hK : LipschitzWith K₀ S) :
    ∃ ε₀ > 0, ∃ N > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∃ (K : ℝ≥0) (B : ℝ),
        LipschitzWith K (fun p : ℝ × ℝ × ℝ => X (p.1, p.2.1, ε * S (p.2.2 / ε))) ∧
        ∀ p : ℝ × ℝ × ℝ, ‖X (p.1, p.2.1, ε * S (p.2.2 / ε))‖ ≤ B) ∧
      (∀ t r (n : ℤ), 0 < (X (t, n, ε * S (r / ε))).2.1) ∧
      ∀ γ : ℝ → ℝ × ℝ × ℝ,
        (∀ s, HasDerivAt γ (X ((γ s).1, (γ s).2.1, ε * S ((γ s).2.2 / ε))) s) →
        ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1 := by
  first
  | exact _root_.solution hX hP h0 hpos hρ hgain hS hS0 h2 hK
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
