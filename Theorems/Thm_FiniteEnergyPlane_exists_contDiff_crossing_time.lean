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
import Theorems.Thm_HryniewiczCriterion_exists_periodic_time_change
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
/-- local inverse of a smooth map with injective derivative between spaces of equal dimension -/
private theorem ob_local_inv (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiffAt ℝ ∞ f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ContDiffAt ℝ ∞ h.symm (f a) := by
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f a).toLinearMap hinj hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : E →L[ℝ] F) a := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f a := by ext v; rfl
    rw [this]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hf.toOpenPartialHomeomorph f hL (by simp), hf.mem_toOpenPartialHomeomorph_source hL (by simp),
    hf.toOpenPartialHomeomorph_coe hL (by simp), ?_⟩
  exact hf.to_localInverse hL (by simp)

private theorem ob_inv_smooth (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hb : Function.Bijective f) (hinj : ∀ a, Function.Injective (fderiv ℝ f a)) :
    ∃ g : F → E, ContDiff ℝ ∞ g ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  let e := Equiv.ofBijective f hb
  refine ⟨e.symm, contDiff_iff_contDiffAt.2 fun y => ?_, e.symm_apply_apply, e.apply_symm_apply⟩
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv hdim (hf.contDiffAt (x := e.symm y)) (hinj _)
  have hy : f (e.symm y) = y := e.apply_symm_apply y
  rw [hy] at h3
  refine h3.congr_of_eventuallyEq ?_
  have : h.target ∈ 𝓝 y := h.open_target.mem_nhds (by
    have := h.map_source h1; rwa [h2, hy] at this)
  filter_upwards [this] with z hz
  rw [Equiv.symm_apply_eq]
  have := h.right_inv hz
  rw [h2] at this; exact this.symm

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

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the derivative of a flow in time and space -/
private theorem ob_flow_total {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → E} {φ : ℝ → E → E}
    (hs : ContDiff ℝ ∞ (fun p : ℝ × E => φ p.1 p.2)) (h0 : ∀ x, φ 0 x = x) (hg : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    (hd : ∀ t x, HasDerivAt (fun s => φ s x) (X (φ t x)) t) (t : ℝ) (p : E) :
    HasFDerivAt (fun q : ℝ × E => φ q.1 q.2) ((fderiv ℝ (φ t) p).comp
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (X p) + ContinuousLinearMap.snd ℝ ℝ E)) (t, p) ∧
      fderiv ℝ (φ t) p (X p) = X (φ t p) := by
  have hφ : ∀ t, ContDiff ℝ ∞ (φ t) := fun t => hs.comp (contDiff_const.prodMk contDiff_id)
  have h1 : fderiv ℝ (φ t) p (X p) = X (φ t p) := by
    have a1 : HasDerivAt (fun s => φ t (φ s p)) (fderiv ℝ (φ t) p (X p)) 0 := by
      have b1 : HasDerivAt (fun s => φ s p) (X p) 0 := by have := hd 0 p; rwa [h0] at this
      have b2 : HasFDerivAt (φ t) (fderiv ℝ (φ t) p) (φ 0 p) := by
        rw [h0]; exact ((hφ t).differentiable (by simp) p).hasFDerivAt
      exact b2.comp_hasDerivAt (0 : ℝ) b1
    have a2 : HasDerivAt (fun s => φ (t + s) p) (X (φ t p)) 0 := by
      have := (hd (t + 0) p).comp_const_add t 0
      rwa [add_zero] at this
    simp only [hg] at a1
    exact a1.unique a2
  refine ⟨?_, h1⟩
  have hF := (hs.differentiable (by simp) (t, p)).hasFDerivAt
  set D := fderiv ℝ (fun p : ℝ × E => φ p.1 p.2) (t, p) with hD
  have d1 : ∀ v : E, D (0, v) = fderiv ℝ (φ t) p v := fun v => by
    have := hF.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
    have h3 : HasFDerivAt (φ t) _ p := this
    rw [h3.fderiv]; simp
  have d2 : D (1, 0) = X (φ t p) := by
    have : HasDerivAt (fun s => φ s p) (D (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt t (f := fun s : ℝ => (s, p)) hF ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))
    exact this.unique (hd t p)
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have : v = v.1 • ((1 : ℝ), (0 : E)) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [this, map_add, map_smul, d1, d2, ← h1, ← map_smul, ← map_add]
  simp

private theorem ob_p21 {γ : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ d s) : HasDerivAt (fun s => (γ s).2.1) d.2.1 s := by
  simpa using h.hasFDerivAt.snd.fst.hasDerivAt

private theorem ob_p22 {γ : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ d s) : HasDerivAt (fun s => (γ s).2.2) d.2.2 s := by
  simpa using h.hasFDerivAt.snd.snd.hasDerivAt

private theorem ob_mid {p : ℝ × ℝ × ℝ} (h : p.2.1 = 0) : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext h rfl)

/-- a differentiable function with positive derivative at its zeros has at most one zero -/
private theorem ob_cross {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (h : ∀ s, f s = 0 → 0 < f' s) {a : ℝ} (ha : f a = 0) :
    (∀ s, a < s → 0 < f s) ∧ ∀ s, s < a → f s < 0 := by
  have key : ∀ {f f' : ℝ → ℝ} (_ : ∀ s, HasDerivAt f (f' s) s) (_ : ∀ s, f s = 0 → 0 < f' s) {a : ℝ} (_ : f a = 0),
      ∀ s, a < s → 0 < f s := by
    intro f f' hf h a ha s hs
    have h1 : ∀ x ∈ Icc a s, -f x ≤ 0 := fun x hx =>
      image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -f x) (f' := fun x => -f' x) (B := fun _ => 0) (B' := fun _ => 0)
        (fun x _ => (hf x).neg.continuousAt.continuousWithinAt) (fun x _ => (hf x).neg.hasDerivWithinAt) (by simp [ha])
        (fun x => hasDerivAt_const x 0) (fun x _ hx => by have := h x (by simpa using hx); simpa using this) hx
    have h2 : 0 ≤ f s := by linarith [h1 s ⟨hs.le, le_rfl⟩]
    refine h2.lt_of_ne fun h3 => ?_
    have h4 := (hf s).tendsto_slope.eventually (lt_mem_nhds (h s h3.symm))
    have h5 : ∀ᶠ u in 𝓝[<] s, 0 < slope f s u := h4.filter_mono (nhdsWithin_mono s fun u hu => ne_of_lt hu)
    obtain ⟨u, hu1, hu2, hu3⟩ := (h5.and (Ioo_mem_nhdsLT hs)).exists
    rw [slope_def_field, ← h3, sub_zero] at hu1
    have := div_neg_of_pos_of_neg (a := f u) (b := u - s)
    have h6 : 0 ≤ f u := by linarith [h1 u ⟨hu2.le, hu3.le⟩]
    exact absurd hu1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos h6 (by linarith)))
  refine ⟨key hf h ha, fun s hs => ?_⟩
  have := key (f := fun u => -f (-u)) (f' := fun u => f' (-u)) (fun u => by
      exact ((hf (-u)).scomp u (hasDerivAt_neg u)).neg.congr_deriv (by simp))
    (fun u hu => h (-u) (by simpa using hu)) (a := -a) (by simp [ha]) (-s) (by linarith)
  simp only [neg_neg] at this
  linarith

/-- The crossing time with the plane `x = 0`, for a complete flow on `ℝ³` whose trajectories cross all planes
`x = n` upwards and run through all of them. -/
private theorem ob_sigma {Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hY : ContDiff ℝ ∞ Y) (hP : Per2 Y) {K : ℝ≥0} (hK : LipschitzWith K Y) {B : ℝ}
    (hB : ∀ p, ‖Y p‖ ≤ B) {c : ℝ} (h0 : ∀ t x, (Y (t, x, 0)).1 = c ∧ (Y (t, x, 0)).2.2 = 0)
    (hcr : ∀ t r (n : ℤ), 0 < (Y (t, n, r)).2.1) {N : ℝ} (hN : 0 < N)
    (hg : ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (Y (γ s)) s) → ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1) :
    ∃ (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => φ p.1 p.2) ∧ (∀ p, φ 0 p = p) ∧ (∀ s t p, φ s (φ t p) = φ (s + t) p) ∧
      (∀ t p, HasDerivAt (fun s => φ s p) (Y (φ t p)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ t, HasDerivAt γ (Y (γ t)) t) → ∀ t, γ t = φ t (γ 0)) ∧
      ContDiff ℝ ∞ σ ∧ (∀ s p, σ (φ s p) = σ p + s) ∧ (∀ p, σ p = 0 ↔ p.2.1 = 0) ∧ (∀ p, 0 < σ p ↔ 0 < p.2.1) ∧
      (∀ t x r, σ (t + 1, x, r) = σ (t, x, r)) ∧ ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x := by
  obtain ⟨φ, hs, φ0, φg, φd, φi, φu⟩ := ob_flow hY hK hB
  have hxd : ∀ p s, HasDerivAt (fun s => (φ s p).2.1) (Y (φ s p)).2.1 s := fun p s => ob_p21 (φd s p)
  have hxc : ∀ p s, (φ s p).2.1 = 0 → 0 < (Y (φ s p)).2.1 := fun p s h => by
    have := hcr (φ s p).1 (φ s p).2.2 0
    rw [Int.cast_zero, ← ob_mid h] at this
    exact this
  have hsurj : ∀ p, ∃ s, (φ s p).2.1 = 0 := by
    intro p
    have hup : ∀ (n : ℕ) s, (φ s p).2.1 + n ≤ (φ (s + n * N) p).2.1 := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        have h1 := ih s
        have h2 := hg (fun s => φ s p) (fun s => φd s p) (s + n * N)
        push_cast
        rw [show s + (n + 1) * N = s + n * N + N by ring]
        linarith
    obtain ⟨n, hn⟩ := exists_nat_ge |(φ 0 p).2.1|
    have h1 := hup n 0
    have h2 := hup n (0 - n * N)
    rw [sub_add_cancel] at h2
    have h3 : (0 : ℝ) - n * N ≤ 0 + n * N := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc : Continuous fun s => (φ s p).2.1 := continuous_iff_continuousAt.2 fun s => (hxd p s).continuousAt
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc h3 hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from
      ⟨by linarith [le_abs_self (φ 0 p).2.1], by linarith [neg_abs_le (φ 0 p).2.1]⟩)
    exact ⟨s, hs⟩
  let j : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun q => (q.2.1, (q.1, 0, q.2.2))
  let J : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hjJ : j = J := rfl
  let M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => φ q.2.1 (q.1, 0, q.2.2)
  have hM : ContDiff ℝ ∞ M := hs.comp (J.contDiff : ContDiff ℝ ∞ J)
  have hMb : Function.Bijective M := by
    constructor
    · rintro ⟨a, s, r⟩ ⟨a', s', r'⟩ h
      change φ s (a, 0, r) = φ s' (a', 0, r') at h
      have e := congrArg (φ (-s')) h
      rw [φg, φg, neg_add_cancel, φ0] at e
      have e1 : (φ (-s' + s) (a, 0, r)).2.1 = 0 := by rw [e]
      have e2 := ob_cross (hxd (a, 0, r)) (hxc (a, 0, r)) (a := 0) (by rw [φ0])
      have e3 : s = s' := by
        rcases lt_trichotomy (-s' + s) 0 with h3 | h3 | h3
        · exact absurd e1 (e2.2 _ h3).ne
        · linarith
        · exact absurd e1 (e2.1 _ h3).ne'
      subst e3
      rw [neg_add_cancel, φ0] at e
      simp only [Prod.mk.injEq, true_and] at e ⊢
      exact e
    · intro p
      obtain ⟨s, hs⟩ := hsurj p
      refine ⟨((φ s p).1, -s, (φ s p).2.2), ?_⟩
      change φ (-s) ((φ s p).1, 0, (φ s p).2.2) = p
      rw [← ob_mid hs, φg, neg_add_cancel, φ0]
  have hMd : ∀ q, HasFDerivAt M ((fderiv ℝ (φ q.2.1) (q.1, 0, q.2.2)).comp
      (((ContinuousLinearMap.fst ℝ ℝ _).smulRight (Y (q.1, 0, q.2.2)) + ContinuousLinearMap.snd ℝ ℝ _).comp J)) q := fun q =>
    HasFDerivAt.comp q (f := J) (ob_flow_total hs φ0 φg φd q.2.1 (q.1, 0, q.2.2)).1 J.hasFDerivAt
  have hMi : ∀ q, Function.Injective (fderiv ℝ M q) := by
    intro q
    rw [(hMd q).fderiv]
    refine (φi _ _).comp ?_
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨α, β, γ⟩ h
    have h' : β • Y (q.1, 0, q.2.2) + (α, 0, γ) = 0 := h
    have h1 := congrArg (fun p => p.2.1) h'
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, add_zero, Prod.snd_zero, Prod.fst_zero] at h1
    have h2 := hcr q.1 q.2.2 0
    rw [Int.cast_zero] at h2
    have h3 : β = 0 := (mul_eq_zero.1 h1).resolve_right h2.ne'
    subst h3
    rw [zero_smul, zero_add] at h'
    simp only [Prod.mk_eq_zero, true_and] at h' ⊢
    exact h'
  obtain ⟨g, hgs, gM, Mg⟩ := ob_inv_smooth rfl hM hMb hMi
  let σ : ℝ × ℝ × ℝ → ℝ := fun p => (g p).2.1
  have hσ : ContDiff ℝ ∞ σ := contDiff_fst.comp (contDiff_snd.comp hgs)
  have hσM : ∀ a s r, σ (φ s (a, 0, r)) = s := fun a s r => by
    have := gM (a, s, r); simp only [σ]; exact congrArg (fun p => p.2.1) this
  have hpM : ∀ p, φ (σ p) ((g p).1, 0, (g p).2.2) = p := fun p => Mg p
  have hσφ : ∀ s p, σ (φ s p) = σ p + s := fun s p => by
    conv_lhs => rw [← hpM p, φg, hσM]
    ring
  have hσ0 : ∀ p, σ p = 0 ↔ p.2.1 = 0 := fun p => by
    constructor
    · intro h; have := hpM p; rw [h, φ0] at this; rw [← this]
    · intro h
      have := hσM p.1 0 p.2.2
      rw [φ0, ← ob_mid h] at this; exact this
  have hσp : ∀ p, 0 < σ p ↔ 0 < p.2.1 := fun p => by
    have e2 := ob_cross (hxd ((g p).1, 0, (g p).2.2)) (hxc _) (a := 0) (by rw [φ0])
    constructor
    · intro h; have := e2.1 _ h; rwa [hpM] at this
    · intro h
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h3 | h3
      · have := e2.2 _ h3; rw [hpM] at this; linarith
      · rw [(hσ0 p).1 h3] at h; exact lt_irrefl _ h
  have hφper : ∀ s p, φ s (p + (1, 0, 0)) = φ s p + (1, 0, 0) := fun s p => by
    have := φu (fun s => φ s p + (1, 0, 0)) (fun s => by
      have h1 := (φd s p).add_const ((1, 0, 0) : ℝ × ℝ × ℝ)
      have h2 : Y (φ s p + (1, 0, 0)) = Y (φ s p) := by
        have := hP.1 (φ s p).1 (φ s p).2.1 (φ s p).2.2
        simpa [Prod.add_def] using this
      rw [h2]; exact h1) s
    simp only [φ0] at this
    exact this.symm
  refine ⟨φ, σ, hs, φ0, φg, φd, φu, hσ, hσφ, hσ0, hσp, fun t x r => ?_, ?_⟩
  · have h1 := hpM (t, x, r)
    have h2 := hφper (σ (t, x, r)) ((g (t, x, r)).1, 0, (g (t, x, r)).2.2)
    rw [h1] at h2
    have e1 : ((t, x, r) : ℝ × ℝ × ℝ) + (1, 0, 0) = (t + 1, x, r) := by simp
    have e2 : (((g (t, x, r)).1, 0, (g (t, x, r)).2.2) : ℝ × ℝ × ℝ) + (1, 0, 0) = ((g (t, x, r)).1 + 1, 0, (g (t, x, r)).2.2) := by simp
    rw [e1, e2] at h2
    rw [← h2, hσM]
  · -- the invariant plane `r = 0`
    let Z : ℝ × ℝ → ℝ × ℝ := fun p => (c, (Y (p.1, p.2, 0)).2.1)
    have hZ : LipschitzWith K Z := LipschitzWith.of_dist_le_mul fun p q => by
      have := hK.dist_le_mul (p.1, p.2, 0) (q.1, q.2, 0)
      have e : dist ((p.1, p.2, 0) : ℝ × ℝ × ℝ) (q.1, q.2, 0) = dist p q := by simp [Prod.dist_eq]
      rw [e] at this
      refine le_trans ?_ this
      rw [Prod.dist_eq (x := Z p), Prod.dist_eq (x := Y (p.1, p.2, 0)), Prod.dist_eq (x := (Y (p.1, p.2, 0)).2)]
      simp only [Z, dist_self]
      exact max_le (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
    have hZs : ContDiff ℝ ∞ Z := contDiff_const.prodMk (contDiff_fst.comp (contDiff_snd.comp (hY.comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))))
    have hZB : ∀ p, ‖Z p‖ ≤ B := fun p => by
      refine le_trans ?_ (hB (p.1, p.2, 0))
      rw [Prod.norm_def (x := Z p), Prod.norm_def (x := Y _), Prod.norm_def (x := (Y _).2)]
      simp only [Z]
      rw [(h0 p.1 p.2).1]
      exact max_le_max le_rfl (le_max_left _ _)
    obtain ⟨Ψ, -, Ψ0, -, Ψd, -, -⟩ := ob_flow hZs hZ hZB
    have hplane : ∀ s t x, φ s (t, x, 0) = ((Ψ s (t, x)).1, (Ψ s (t, x)).2, 0) := fun s t x => by
      have := φu (fun s => ((Ψ s (t, x)).1, (Ψ s (t, x)).2, 0)) (fun s => by
        have h1 := (hasFDerivAt_fst.comp_hasDerivAt s (Ψd s (t, x))).prodMk
          ((hasFDerivAt_snd.comp_hasDerivAt s (Ψd s (t, x))).prodMk (hasDerivAt_const s (0 : ℝ)))
        refine h1.congr_deriv ?_
        ext
        · exact (h0 _ _).1.symm
        · rfl
        · exact (h0 _ _).2.symm) s
      simp only [Ψ0] at this
      exact this.symm
    have hfst : ∀ s t x, (φ s (t, x, 0)).1 = t + c * s := fun s t x => by
      have hd : ∀ u, HasDerivAt (fun u => (φ u (t, x, 0)).1 - c * u) 0 u := fun u => by
        have h1 := (hasFDerivAt_fst.comp_hasDerivAt u (φd u (t, x, 0))).sub ((hasDerivAt_id u).const_mul c)
        refine h1.congr_deriv ?_
        rw [hplane u t x]
        have := (h0 (Ψ u (t, x)).1 (Ψ u (t, x)).2).1
        simp [this]
      have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
      simp only [φ0, mul_zero, sub_zero] at this
      linarith
    have hgr : ∀ t x, (g (t, x, 0)).2.2 = 0 := fun t x => by
      have h1 := congrArg (φ (-σ (t, x, 0))) (hpM (t, x, 0))
      rw [φg, neg_add_cancel, φ0, hplane] at h1
      exact congrArg (fun p => p.2.2) h1
    intro t
    have hσx : ContDiff ℝ ∞ fun x => σ (t, x, 0) := hσ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have hcont : Continuous (deriv fun x => σ (t, x, 0)) := hσx.continuous_deriv (by simp)
    have hline : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((t, x, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) x := fun x =>
      (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x 0))
    have hne : ∀ x, deriv (fun x => σ (t, x, 0)) x ≠ 0 := by
      intro x hx
      have b1 : HasDerivAt (fun x => g (t, x, 0)) (fderiv ℝ g (t, x, 0) (0, 1, 0)) x :=
        HasFDerivAt.comp_hasDerivAt x (f := fun x : ℝ => ((t, x, 0) : ℝ × ℝ × ℝ)) ((hgs.differentiable (by simp) _).hasFDerivAt) (hline x)
      set w := fderiv ℝ g (t, x, 0) (0, 1, 0) with hw
      have w2 : w.2.1 = 0 := by
        rw [← hx]
        exact (ob_p21 b1).deriv.symm
      have w3 : w.2.2 = 0 := by
        have b2 := ob_p22 b1
        have b3 : HasDerivAt (fun x => (g (t, x, 0)).2.2) 0 x := by
          rw [show (fun x => (g (t, x, 0)).2.2) = fun _ => 0 from funext (hgr t)]; exact hasDerivAt_const _ _
        exact b2.unique b3
      have b4 := ((hM.differentiable (by simp) (g (t, x, 0))).hasFDerivAt).comp_hasDerivAt x b1
      have b5 : fderiv ℝ M (g (t, x, 0)) w = (0, 1, 0) := by
        refine b4.unique ?_
        rw [show (M ∘ fun x => g (t, x, 0)) = fun x => (t, x, 0) from funext fun x => Mg _]
        exact hline x
      -- first component of `M` along the plane
      have b6 : HasDerivAt (fun a => (M (a, (g (t, x, 0)).2.1, 0)).1) (fderiv ℝ M (g (t, x, 0)) (1, 0, 0)).1 (g (t, x, 0)).1 := by
        have : HasFDerivAt M (fderiv ℝ M (g (t, x, 0))) ((g (t, x, 0)).1, (g (t, x, 0)).2.1, 0) := by
          have e : (((g (t, x, 0)).1, (g (t, x, 0)).2.1, 0) : ℝ × ℝ × ℝ) = g (t, x, 0) := Prod.ext rfl (Prod.ext rfl (hgr t x).symm)
          rw [e]; exact (hM.differentiable (by simp) _).hasFDerivAt
        exact hasFDerivAt_fst.comp_hasDerivAt _ (HasFDerivAt.comp_hasDerivAt _
          (f := fun a : ℝ => ((a, (g (t, x, 0)).2.1, 0) : ℝ × ℝ × ℝ)) this
          ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))))
      have b7 : HasDerivAt (fun a => (M (a, (g (t, x, 0)).2.1, 0)).1) 1 (g (t, x, 0)).1 := by
        have : (fun a => (M (a, (g (t, x, 0)).2.1, 0)).1) = fun a => a + c * (g (t, x, 0)).2.1 := funext fun a => hfst _ _ _
        rw [this]; exact (hasDerivAt_id' _).add_const _
      have b8 := b6.unique b7
      have w1 : w = w.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
        ext
        · simp
        · simpa using w2
        · simpa using w3
      rw [w1, map_smul] at b5
      have b9 := congrArg Prod.fst b5
      simp only [Prod.smul_fst, b8, smul_eq_mul, mul_one] at b9
      rw [b9, zero_smul] at b5
      have := congrArg (fun p => p.2.1) b5
      simp at this
    have hpos : 0 < deriv (fun x => σ (t, x, 0)) 0 := by
      set D := fderiv ℝ σ (t, 0, 0) with hD
      have hσd : HasFDerivAt σ D (t, 0, 0) := (hσ.differentiable (by simp) _).hasFDerivAt
      have c1 : D (Y (t, 0, 0)) = 1 := by
        have a1 : HasDerivAt (fun s => σ (φ s (t, 0, 0))) (D (Y (t, 0, 0))) 0 := by
          have : HasFDerivAt σ D (φ 0 (t, 0, 0)) := by rw [φ0]; exact hσd
          have h2 := φd 0 (t, 0, 0)
          rw [φ0] at h2
          exact this.comp_hasDerivAt (0 : ℝ) h2
        have a2 : HasDerivAt (fun s => σ (φ s (t, 0, 0))) 1 0 := by
          simp only [hσφ]; exact (hasDerivAt_id' _).const_add _
        exact a1.unique a2
      have c2 : D (1, 0, 0) = 0 := by
        have a1 : HasDerivAt (fun a : ℝ => σ (a, 0, 0)) (D (1, 0, 0)) t := HasFDerivAt.comp_hasDerivAt t
          (f := fun a : ℝ => ((a, 0, 0) : ℝ × ℝ × ℝ)) hσd ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
        have a2 : (fun a : ℝ => σ (a, 0, 0)) = fun _ => 0 := funext fun a => (hσ0 _).2 rfl
        rw [a2] at a1
        exact a1.unique (hasDerivAt_const _ _)
      have c3 : deriv (fun x => σ (t, x, 0)) 0 = D (0, 1, 0) :=
        (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun x : ℝ => ((t, x, 0) : ℝ × ℝ × ℝ)) hσd (hline 0)).deriv
      have c4 : Y (t, 0, 0) = c • ((1, 0, 0) : ℝ × ℝ × ℝ) + (Y (t, 0, 0)).2.1 • (0, 1, 0) := by
        ext
        · simp [(h0 t 0).1]
        · simp
        · simp [(h0 t 0).2]
      rw [c4, map_add, map_smul, map_smul, c2, smul_zero, zero_add, ← c3, smul_eq_mul] at c1
      have c5 := hcr t 0 0
      rw [Int.cast_zero] at c5
      by_contra hcon
      nlinarith [mul_nonpos_of_nonneg_of_nonpos c5.le (not_lt.1 hcon)]
    intro x
    by_contra hcon
    obtain ⟨y, -, hy⟩ := (isPreconnected_univ (α := ℝ)).intermediate_value (mem_univ x) (mem_univ (0 : ℝ)) hcont.continuousOn
      ⟨not_lt.1 hcon, hpos.le⟩
    exact hne y hy

end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution {Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hY : ContDiff ℝ ∞ Y)
    (hP : (∀ t x r, Y (t + 1, x, r) = Y (t, x, r)) ∧ ∀ t x r, Y (t, x + 1, r) = Y (t, x, r))
    {K : ℝ≥0} (hK : LipschitzWith K Y) {B : ℝ} (hB : ∀ p, ‖Y p‖ ≤ B) {c : ℝ}
    (h0 : ∀ t x, (Y (t, x, 0)).1 = c ∧ (Y (t, x, 0)).2.2 = 0)
    (hcr : ∀ t r (n : ℤ), 0 < (Y (t, n, r)).2.1) {N : ℝ} (hN : 0 < N)
    (hg : ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (Y (γ s)) s) →
      ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1) :
    ∃ (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => φ p.1 p.2) ∧ (∀ p, φ 0 p = p) ∧
      (∀ s t p, φ s (φ t p) = φ (s + t) p) ∧ (∀ t p, HasDerivAt (fun s => φ s p) (Y (φ t p)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ t, HasDerivAt γ (Y (γ t)) t) → ∀ t, γ t = φ t (γ 0)) ∧
      ContDiff ℝ ∞ σ ∧ (∀ s p, σ (φ s p) = σ p + s) ∧ (∀ p, σ p = 0 ↔ p.2.1 = 0) ∧
      (∀ p, 0 < σ p ↔ 0 < p.2.1) ∧ (∀ t x r, σ (t + 1, x, r) = σ (t, x, r)) ∧
      ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x :=
  ob_sigma hY hP hK hB h0 hcr hN hg

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `Y` be a smooth, bounded, Lipschitz vector field on `ℝ³ = {(t, x, r)}`, `1`-periodic in `t`
and in `x`, with `t`-component `c` and zero `r`-component on `{r = 0}`. Suppose that `Y` has
positive `x`-component on every plane `{x = n}`, `n ∈ ℤ`, and that along every integral curve `x`
increases by at least `1` in time `N`. Then the flow `φ` of `Y` is complete and smooth, and there
is a smooth function `σ`, the signed time elapsed since crossing `{x = 0}`: `σ (φ s p) = σ p + s`, `σ p` has
the sign of `x`, `σ` is `1`-periodic in `t` and increasing in `x` on `{r = 0}`. -/
theorem exists_contDiff_crossing_time {Y : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hY : ContDiff ℝ ∞ Y)
    (hP : (∀ t x r, Y (t + 1, x, r) = Y (t, x, r)) ∧ ∀ t x r, Y (t, x + 1, r) = Y (t, x, r))
    {K : ℝ≥0} (hK : LipschitzWith K Y) {B : ℝ} (hB : ∀ p, ‖Y p‖ ≤ B) {c : ℝ}
    (h0 : ∀ t x, (Y (t, x, 0)).1 = c ∧ (Y (t, x, 0)).2.2 = 0)
    (hcr : ∀ t r (n : ℤ), 0 < (Y (t, n, r)).2.1) {N : ℝ} (hN : 0 < N)
    (hg : ∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ s, HasDerivAt γ (Y (γ s)) s) →
      ∀ s, (γ s).2.1 + 1 ≤ (γ (s + N)).2.1) :
    ∃ (φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => φ p.1 p.2) ∧ (∀ p, φ 0 p = p) ∧
      (∀ s t p, φ s (φ t p) = φ (s + t) p) ∧ (∀ t p, HasDerivAt (fun s => φ s p) (Y (φ t p)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ × ℝ, (∀ t, HasDerivAt γ (Y (γ t)) t) → ∀ t, γ t = φ t (γ 0)) ∧
      ContDiff ℝ ∞ σ ∧ (∀ s p, σ (φ s p) = σ p + s) ∧ (∀ p, σ p = 0 ↔ p.2.1 = 0) ∧
      (∀ p, 0 < σ p ↔ 0 < p.2.1) ∧ (∀ t x r, σ (t + 1, x, r) = σ (t, x, r)) ∧
      ∀ t x, 0 < deriv (fun x => σ (t, x, 0)) x := by
  first
  | exact _root_.solution hY hP hK hB h0 hcr hN hg
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
