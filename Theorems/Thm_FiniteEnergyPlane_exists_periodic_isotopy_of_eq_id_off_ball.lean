import Mathlib
import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Theorems.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Theorems.Thm_FiniteEnergyPlane_exists_smooth_isotopy_of_eq_id_off_ball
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
end flow
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- a compactly supported plane diffeomorphism is the time-one map of a path that is equivariant under integer shifts -/
private theorem ob_isotopy_periodic {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hb : Function.Bijective ψ)
    (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r₀ : ℝ} (hr₀ : ∀ z, r₀ ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧ (∀ z, G (0, z) = z) ∧
      (∀ θ z, ψ (G (θ + 1, z)) = G (θ, z)) ∧ ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  obtain ⟨χ, hχ, a1, a2⟩ := ob_inv_smooth rfl hψ hb hi
  have hχb : Function.Bijective χ := ⟨Function.LeftInverse.injective a2, Function.RightInverse.surjective a1⟩
  have hχr : ∀ z, r₀ ≤ ‖z‖ → χ z = z := fun z hz => by have := a1 z; rwa [hr₀ z hz] at this
  have hχi : ∀ z, Function.Injective (fderiv ℝ χ z) := fun z => by
    have h1 := ((hψ.differentiable (by simp)) (χ z)).hasFDerivAt.comp z ((hχ.differentiable (by simp)) z).hasFDerivAt
    rw [show ψ ∘ χ = id from funext a2] at h1
    have h2 := h1.unique (hasFDerivAt_id z)
    intro u v huv
    have := DFunLike.congr_fun h2 u
    have h3 := DFunLike.congr_fun h2 v
    rw [ContinuousLinearMap.comp_apply, huv] at this
    rw [ContinuousLinearMap.comp_apply] at h3
    exact this.symm.trans h3
  obtain ⟨G₀, M₀, hG, g1, g2, g3, g4⟩ := exists_smooth_isotopy_of_eq_id_off_ball hχ hχb hχi hχr
  -- integer iterates
  let e : ℂ ≃ ℂ := ⟨χ, ψ, a2, a1⟩
  let p : ℤ → ℂ → ℂ := fun n z => (e ^ n) z
  have p1 : ∀ (n : ℤ) z, p (n + 1) z = p n (χ z) := fun n z => by
    simp only [p, zpow_add_one]; rfl
  have p1' : ∀ (n : ℤ) z, p (n + 1) z = χ (p n z) := fun n z => by
    simp only [p, add_comm n 1, zpow_one_add]; rfl
  have pm : ∀ (n : ℤ) z, p (n - 1) z = p n (ψ z) := fun n z => by
    simp only [p, zpow_sub_one]; rfl
  have ps : ∀ n, ContDiff ℝ ∞ (p n) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact contDiff_id
    | succ n ih => rw [show p (n + 1) = p n ∘ χ from funext (p1 _)]; exact ih.comp hχ
    | pred n ih => rw [show p (-n - 1) = p (-n) ∘ ψ from funext (pm _)]; exact ih.comp hψ
  have pr : ∀ n z, r₀ ≤ ‖z‖ → p n z = z := by
    intro n z hz
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [p1, hχr z hz, ih]
    | pred n ih => rw [pm, hr₀ z hz, ih]
  have pinv : ∀ n z, p (-n) (p n z) = z := fun n z => by
    simp only [p]; rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
  have pb : ∀ n, Function.Bijective (p n) := fun n => (e ^ n).bijective
  have pj : ∀ n z, Function.Injective (fderiv ℝ (p n) z) := fun n z => by
    have h1 := ((ps (-n)).differentiable (by simp) (p n z)).hasFDerivAt.comp z ((ps n).differentiable (by simp) z).hasFDerivAt
    rw [show p (-n) ∘ p n = id from funext (pinv n)] at h1
    have h2 := h1.unique (hasFDerivAt_id z)
    intro u v huv
    have := DFunLike.congr_fun h2 u
    have h3 := DFunLike.congr_fun h2 v
    rw [ContinuousLinearMap.comp_apply, huv] at this
    rw [ContinuousLinearMap.comp_apply] at h3
    exact this.symm.trans h3
  let G : ℝ × ℂ → ℂ := fun q => p ⌊q.1⌋ (G₀ (q.1 - ⌊q.1⌋, q.2))
  have loc : ∀ (n : ℤ) (θ : ℝ) z, (n : ℝ) - 1 < θ → θ < n + 1 → G (θ, z) = p (n - 1) (G₀ (θ - n + 1, G₀ (θ - n, z))) := by
    intro n θ z h1 h2
    rcases lt_or_ge θ n with h | h
    · have : ⌊θ⌋ = n - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp only [G, this]
      rw [g2 (θ - n) (by linarith)]; push_cast; ring_nf
    · have : ⌊θ⌋ = n := Int.floor_eq_iff.2 ⟨h, h2⟩
      simp only [G, this]
      rw [g3 (θ - n + 1) (by linarith), ← p1]; ring_nf
  refine ⟨G, max M₀ r₀, ?_, fun θ z hz => ?_, fun z => ?_, fun θ z => ?_, fun θ => ⟨?_, fun z => ?_⟩⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨θ, z⟩
    have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => p (⌊θ⌋ - 1) (G₀ (q.1 - ⌊θ⌋ + 1, G₀ (q.1 - ⌊θ⌋, q.2))) :=
      (ps _).comp (hG.comp (((contDiff_fst.sub contDiff_const).add contDiff_const).prodMk
        (hG.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))))
    refine h.contDiffAt.congr_of_eventuallyEq ?_
    have : Ioo ((⌊θ⌋ : ℝ) - 1) (⌊θ⌋ + 1) ×ˢ (univ : Set ℂ) ∈ 𝓝 (θ, z) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith [Int.floor_le θ], Int.lt_floor_add_one θ⟩, mem_univ _⟩
    filter_upwards [this] with q hq using loc _ q.1 q.2 hq.1.1 hq.1.2
  · simp only [G]
    rw [g1 _ _ ((le_max_left _ _).trans hz), pr _ _ ((le_max_right _ _).trans hz)]
  · simp only [G, Int.floor_zero, Int.cast_zero, sub_zero]
    rw [g2 0 le_rfl]; rfl
  · simp only [G, Int.floor_add_one]
    rw [p1', a2]; push_cast; ring_nf
  · change Function.Bijective (p ⌊θ⌋ ∘ fun z => G₀ (θ - ⌊θ⌋, z))
    exact (pb _).comp (g4 _).1
  · have h1 := ((ps ⌊θ⌋).differentiable (by simp) (G₀ (θ - ⌊θ⌋, z))).hasFDerivAt
    have h2 : HasFDerivAt (fun z => G₀ (θ - ⌊θ⌋, z)) _ z :=
      ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
    have h3 : HasFDerivAt (fun z => G (θ, z)) _ z :=
      HasFDerivAt.comp (g := p ⌊θ⌋) (f := fun z => G₀ (θ - ⌊θ⌋, z)) z h1 h2
    rw [h3.fderiv]
    exact (pj _ _).comp ((g4 _).2 z)

end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the local inverse is smooth near the image point -/
private theorem ob_local_inv' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} {a : E}
    (hf : ContDiff ℝ ∞ f) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ (h : E → F) = f ∧ ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ h.symm y := by
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv hdim (hf.contDiffAt (x := a)) hinj
  refine ⟨h, h1, h2, ?_⟩
  have h4 : h.symm (f a) = a := by have := h.left_inv h1; rwa [h2] at this
  have ho : ∀ᶠ x in 𝓝 a, Function.Injective (fderiv ℝ f x) :=
    (hf.continuous_fderiv (by simp)).continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have ho' : ∀ᶠ y in 𝓝 (f a), Function.Injective (fderiv ℝ f (h.symm y)) := by
    have ho2 : ∀ᶠ x in 𝓝 (h.symm (f a)), Function.Injective (fderiv ℝ f x) := by rw [h4]; exact ho
    exact h3.continuousAt.eventually ho2
  have ht : h.target ∈ 𝓝 (f a) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2] at this)
  filter_upwards [ho', ht] with y hy hyt
  let L : E ≃L[ℝ] F := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f (h.symm y)).toLinearMap hy hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] F) (h.symm y) := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f (h.symm y) := by ext v; rfl
    rw [this, h2]; exact (hf.differentiable (by simp) _).hasFDerivAt
  exact h.contDiffAt_symm hyt hL (by rw [h2]; exact hf.contDiffAt)

/-- a global section `e(ℂ)` of the Reeb flow on `S \ Q` -/
private structure Sec (H : V 1 → ℝ) (Q : Set (V 1)) (Φ : ℝ → V 1 → V 1) (e : ℂ → V 1) : Prop where
  star : IsStrictlyStarShapedLevel H
  sm : ContDiff ℝ ∞ (fun p : ℝ × V 1 => Φ p.1 p.2)
  zero : ∀ x, Φ 0 x = x
  grp : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  dinj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  lev : ∀ t x, H (Φ t x) = H x
  der : ∀ t, ∀ x, H x = 1 → HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t
  inv : ∀ s y, y ∉ Q → Φ s y ∉ Q
  esm : ContDiff ℝ ∞ e
  mem : ∀ z, H (e z) = 1
  nQ : ∀ z, e z ∉ Q
  inj : Function.Injective e
  tr : ∀ z v (β : ℝ), fderiv ℝ e z v + β • reeb H (e z) = 0 → v = 0 ∧ β = 0
  emb : ∀ z₀, ∀ W ∈ 𝓝 z₀, ∃ N ∈ 𝓝 (e z₀), ∀ z, e z ∈ N → z ∈ W
  cl : ∀ y, H y = 1 → y ∉ Q → y ∉ range e → ∃ N ∈ 𝓝 y, ∀ z, e z ∉ N
  fwd : ∀ y, H y = 1 → y ∉ Q → ∃ s > 0, Φ s y ∈ range e
  bwd : ∀ y, H y = 1 → y ∉ Q → ∃ s < 0, Φ s y ∈ range e

private theorem finrank_V1 : Module.finrank ℝ (V 1) = 4 := by simp [V]

private theorem star_ne {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1} (h : H y = 1) : y ≠ 0 := by
  rintro rfl; have := hH.2.2 0 h; simp at this

private theorem star_scale {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {y : V 1} {c : ℝ} (hc : 0 < c) (h : H y = 1) (h' : H (c • y) = 1) :
    c = 1 :=
  (hH.2.1 y (star_ne hH h)).unique ⟨hc, h'⟩ ⟨one_pos, by rwa [one_smul]⟩

/-- A smooth curve in the level has velocity in `ker dH`. -/
private theorem star_tangent {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → V 1} {f' : E →L[ℝ] V 1} {x : E} (hf : HasFDerivAt f f' x) (h : ∀ x, H (f x) = 1) (v : E) : fderiv ℝ H (f x) (f' v) = 0 := by
  have h1 := ((hH.1.differentiable (by simp)) (f x)).hasFDerivAt.comp x hf
  have h2 : (H ∘ f) = fun _ => 1 := funext h
  rw [h2] at h1
  have := h1.unique (hasFDerivAt_const (1 : ℝ) x)
  exact DFunLike.congr_fun this v

namespace Sec
variable {H : V 1 → ℝ} {Q : Set (V 1)} {Φ : ℝ → V 1 → V 1} {e : ℂ → V 1}
private theorem loc (S : Sec H Q Φ e) (z₀ : ℂ) : ∃ (ζ : V 1 → ℂ) (σ : V 1 → ℝ), (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ ζ y) ∧ (∀ᶠ y in 𝓝 (e z₀), ContDiffAt ℝ ∞ σ y) ∧
    ζ (e z₀) = z₀ ∧ σ (e z₀) = 0 ∧ (∀ᶠ y in 𝓝 (e z₀), H y = 1 → Φ (σ y) (e (ζ y)) = y) ∧
    ∀ᶠ q : ℂ × ℝ in 𝓝 (z₀, 0), σ (Φ q.2 (e q.1)) = q.2 ∧ ζ (Φ q.2 (e q.1)) = q.1 := by
  let m : ℝ × ℂ × ℝ → V 1 := fun q => q.1 • Φ q.2.2 (e q.2.1)
  have hm : ContDiff ℝ ∞ m := contDiff_fst.smul (S.sm.comp ((contDiff_snd.comp contDiff_snd).prodMk
    (S.esm.comp (contDiff_fst.comp contDiff_snd))))
  have m0 : m (1, z₀, 0) = e z₀ := by simp [m, S.zero]
  -- the derivative of `m` at the base point
  have hd : ∀ γ v β, fderiv ℝ m (1, z₀, 0) (γ, v, β) = γ • e z₀ + (fderiv ℝ e z₀ v + β • reeb H (e z₀)) := by
    intro γ v β
    have hD := (hm.differentiable (by simp) (1, z₀, 0)).hasFDerivAt
    set D := fderiv ℝ m (1, z₀, 0)
    have a1 : D (1, 0, 0) = e z₀ := by
      have h1 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun c : ℝ => ((c, z₀, 0) : ℝ × ℂ × ℝ)) hD
        ((hasDerivAt_id' _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
      have h2 : HasDerivAt (fun c : ℝ => c • e z₀) (e z₀) 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const (e z₀)
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
      simp [m, S.zero]
    have a2 : D (0, v, 0) = fderiv ℝ e z₀ v := by
      have h1 := HasFDerivAt.comp z₀ (f := fun z : ℂ => ((1, z, 0) : ℝ × ℂ × ℝ)) hD
        ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)))
      have h2 : (m ∘ fun z : ℂ => ((1, z, 0) : ℝ × ℂ × ℝ)) = e := by ext1 z; simp [m, S.zero]
      rw [h2] at h1
      rw [h1.fderiv]; simp
    have a3 : D (0, 0, 1) = reeb H (e z₀) := by
      have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((1, z₀, s) : ℝ × ℂ × ℝ)) hD
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))
      have h2 := S.der 0 (e z₀) (S.mem _)
      rw [S.zero] at h2
      refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_))
      simp [m]
    have : ((γ, v, β) : ℝ × ℂ × ℝ) = γ • (1, 0, 0) + ((0, v, 0) + β • (0, 0, 1)) := by simp
    rw [this, map_add, map_add, map_smul, map_smul, a1, a2, a3]
  have hinj : Function.Injective (fderiv ℝ m (1, z₀, 0)) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨γ, v, β⟩ h
    rw [hd] at h
    have h1 := congrArg (fderiv ℝ H (e z₀)) h
    have t1 := star_tangent S.star (S.esm.differentiable (by simp) z₀).hasFDerivAt S.mem v
    have t2 : fderiv ℝ H (e z₀) (reeb H (e z₀)) = 0 := by
      have h2 := S.der 0 (e z₀) (S.mem _)
      have := star_tangent S.star h2.hasFDerivAt (fun s => by rw [S.lev]; exact S.mem _) 1
      simpa [S.zero] using this
    rw [map_add, map_add, map_smul, map_smul, t1, t2, smul_zero, add_zero, add_zero, map_zero, smul_eq_mul] at h1
    have h3 : γ = 0 := (mul_eq_zero.1 h1).resolve_right (S.star.2.2 _ (S.mem _)).ne'
    subst h3
    rw [zero_smul, zero_add] at h
    obtain ⟨rfl, rfl⟩ := S.tr _ _ _ h
    rfl
  have hdim : Module.finrank ℝ (ℝ × ℂ × ℝ) = Module.finrank ℝ (V 1) := by
    rw [finrank_V1]; simp [Complex.finrank_real_complex]
  obtain ⟨h, h1, h2, h3⟩ := ob_local_inv' hdim hm hinj
  rw [m0] at h3
  have h4 : h.symm (e z₀) = (1, z₀, 0) := by
    have := h.left_inv h1; rwa [h2, m0] at this
  have hc : ContinuousAt h.symm (e z₀) := h3.self_of_nhds.continuousAt
  refine ⟨fun y => (h.symm y).2.1, fun y => (h.symm y).2.2, h3.mono fun y hy => contDiffAt_fst.comp _ (contDiffAt_snd.comp _ hy),
    h3.mono fun y hy => contDiffAt_snd.comp _ (contDiffAt_snd.comp _ hy), by simp [h4], by simp [h4], ?_, ?_⟩
  · have ht : h.target ∈ 𝓝 (e z₀) := h.open_target.mem_nhds (by have := h.map_source h1; rwa [h2, m0] at this)
    have hp : ∀ᶠ y in 𝓝 (e z₀), 0 < (h.symm y).1 := (continuousAt_fst.comp hc).eventually (lt_mem_nhds (by simp [h4]))
    filter_upwards [ht, hp] with y hy hy2 hy3
    have h5 := h.right_inv hy
    rw [h2] at h5
    have h6 : (h.symm y).1 • Φ (h.symm y).2.2 (e (h.symm y).2.1) = y := h5
    have h7 : (h.symm y).1 = 1 := star_scale S.star hy2 (y := Φ (h.symm y).2.2 (e (h.symm y).2.1)) (by rw [S.lev]; exact S.mem _) (by rw [h6]; exact hy3)
    rwa [h7, one_smul] at h6
  · have hc2 : ContinuousAt (fun q : ℂ × ℝ => ((1, q.1, q.2) : ℝ × ℂ × ℝ)) (z₀, 0) := by fun_prop
    filter_upwards [hc2.eventually (h.open_source.mem_nhds h1)] with q hq
    have h5 := h.left_inv hq
    rw [h2] at h5
    have h6 : m (1, q.1, q.2) = Φ q.2 (e q.1) := by simp [m]
    rw [h6] at h5
    rw [h5]; exact ⟨rfl, rfl⟩

end Sec
end FiniteEnergyPlane
end

section
set_option autoImplicit false
namespace FiniteEnergyPlane
 open Metric Set Filter Topology
 open scoped ContDiff NNReal
/-- the pair of a complex number -/
private noncomputable def pr : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
end FiniteEnergyPlane
end

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

private theorem solution {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hb : Function.Bijective ψ) (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r₀ : ℝ}
    (hr₀ : ∀ z, r₀ ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧
      (∀ z, G (0, z) = z) ∧ (∀ θ z, ψ (G (θ + 1, z)) = G (θ, z)) ∧
      ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) :=
  ob_isotopy_periodic hψ hb hi hr₀

end

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- Let `ψ` be a smooth bijection of the plane with injective derivative at every point which is the
identity outside a ball. There is a smooth family `G θ`, `θ ∈ ℝ`, of diffeomorphisms of the plane,
all equal to the identity outside one ball, with `G 0 = id` and `ψ ∘ G (θ + 1) = G θ`. -/
theorem exists_periodic_isotopy_of_eq_id_off_ball {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hb : Function.Bijective ψ) (hi : ∀ z, Function.Injective (fderiv ℝ ψ z)) {r₀ : ℝ}
    (hr₀ : ∀ z, r₀ ≤ ‖z‖ → ψ z = z) :
    ∃ (G : ℝ × ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ G ∧ (∀ θ z, M ≤ ‖z‖ → G (θ, z) = z) ∧
      (∀ z, G (0, z) = z) ∧ (∀ θ z, ψ (G (θ + 1, z)) = G (θ, z)) ∧
      ∀ θ, Function.Bijective (fun z => G (θ, z)) ∧
        ∀ z, Function.Injective (fderiv ℝ (fun z => G (θ, z)) z) := by
  first
  | exact _root_.solution hψ hb hi hr₀
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
