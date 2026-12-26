import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_TeschlODE_Planar_generalized_poincare_bendixson
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_tendsto_atBot_of_sublevel
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_fderiv_eq_smul_id
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Theorems.Thm_FiniteEnergyPlane_exists_local_separatrices
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_omega0_ds_dt_ne_zero_of_charField_eq_zero_of_isImmersedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_immersedDisk_smul_charField_add
import Theorems.Thm_FiniteEnergyPlane_eventually_exists_immersedDisk_charField_add
import Theorems.Thm_FlowCalculus_fderiv_comp_time_space_apply
import Theorems.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.Thm_FiniteEnergyPlane_omega0_antisymm
import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.Thm_FiniteEnergyPlane_exists_reebFlow
import Theorems.Thm_FiniteEnergyPlane_exists_injOn_of_norm_fderivWithin_sub_le

section




set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A smooth compactly supported planar field with its flow. -/
private structure CF (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) : Prop where
  Xs : ContDiff ℝ ∞ X
  sup : HasCompactSupport X
  s : ContDiff ℝ ∞ fun p : ℝ × ℂ => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  d : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t
  inj : ∀ t x, Function.Injective (fderiv ℝ (Φ t) x)
  push : ∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)

private theorem CF.exists {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hs : HasCompactSupport X) : ∃ Φ, CF X Φ := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hX
    ⟨tsupport X, hs, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩
  exact ⟨Φ, hX, hs, h1, h2, h3, h4, h5, h6⟩

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem cont (F : CF X Φ) : Continuous fun p : ℝ × ℂ => Φ p.1 p.2 := F.s.continuous

private theorem ct (F : CF X Φ) (x : ℂ) : Continuous fun t => Φ t x :=
  F.cont.comp (continuous_id.prodMk continuous_const)

private theorem cx (F : CF X Φ) (t : ℝ) : Continuous (Φ t) := F.cont.comp (by fun_prop : Continuous fun x : ℂ => (t, x))

private theorem sx (F : CF X Φ) (t : ℝ) : ContDiff ℝ ∞ (Φ t) := F.s.comp (contDiff_const.prodMk contDiff_id)

private theorem back (F : CF X Φ) (t : ℝ) (x : ℂ) : Φ (-t) (Φ t x) = x := by rw [F.add, neg_add_cancel, F.zero]

private theorem forth (F : CF X Φ) (t : ℝ) (x : ℂ) : Φ t (Φ (-t) x) = x := by rw [F.add, add_neg_cancel, F.zero]

private theorem eq_iff (F : CF X Φ) {t s : ℝ} {x y : ℂ} : Φ t x = Φ s y ↔ Φ (t - s) x = y := by
  constructor
  · intro h
    have := congrArg (Φ (-s)) h
    rwa [F.back, F.add, neg_add_eq_sub] at this
  · intro h
    rw [← h, F.add]; congr 1; ring

private theorem injective (F : CF X Φ) (t : ℝ) : Function.Injective (Φ t) := fun x y h => by
  rw [← F.back t x, h, F.back]

/-- the time map as a homeomorphism -/
private def homeo (F : CF X Φ) (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := Φ t
  invFun := Φ (-t)
  left_inv := F.back t
  right_inv := F.forth t
  continuous_toFun := F.cx t
  continuous_invFun := F.cx (-t)

private theorem lip (F : CF X Φ) : ∃ C : ℝ≥0, LipschitzWith C X :=
  (F.Xs.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport F.sup one_ne_zero

/-- integral curves are flow lines -/
private theorem uniq (F : CF X Φ) {σ : ℝ → ℂ} (hσ : ∀ t, HasDerivAt σ (X (σ t)) t) (t : ℝ) : σ t = Φ t (σ 0) := by
  obtain ⟨C, hC⟩ := F.lip
  have := ODE_solution_unique_univ (v := fun _ => X) (K := C) (s := fun _ => univ) (t₀ := 0) (f := σ)
    (g := fun t => Φ t (σ 0)) (fun _ => hC.lipschitzOnWith) (fun t => ⟨hσ t, trivial⟩)
    (fun t => ⟨F.d t _, trivial⟩) (F.zero _).symm
  exact congrFun this t

/-- an integral curve on a forward interval is a flow line there -/
private theorem uniqOn (F : CF X Φ) {σ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn σ (Icc a b))
    (hσ : ∀ t ∈ Ico a b, HasDerivWithinAt σ (X (σ t)) (Ici t) t) (t : ℝ) (ht : t ∈ Icc a b) :
    σ t = Φ (t - a) (σ a) := by
  obtain ⟨C, hC⟩ := F.lip
  have h2 : ∀ t, HasDerivAt (fun t => Φ (t - a) (σ a)) (X (Φ (t - a) (σ a))) t := fun t =>
    (F.d (t - a) (σ a)).comp_sub_const t a
  exact ODE_solution_unique (v := fun _ => X) (K := C) (fun _ => hC) hc hσ
    (fun t _ => (h2 t).continuousAt.continuousWithinAt) (fun t _ => (h2 t).hasDerivWithinAt)
    (by simp [F.zero]) ht

private theorem fix (F : CF X Φ) {z : ℂ} (hz : X z = 0) (t : ℝ) : Φ t z = z :=
  (F.uniq (σ := fun _ => z) (fun t => by rw [hz]; exact hasDerivAt_const _ _) t).symm

private theorem ne_zero (F : CF X Φ) {x : ℂ} (hx : X x ≠ 0) (t : ℝ) : X (Φ t x) ≠ 0 := fun h => hx (by
  have := F.fix h (-t)
  rw [F.back] at this; rwa [← this] at h)

private theorem ne_fix (F : CF X Φ) {x z : ℂ} (hz : X z = 0) (hx : x ≠ z) (t : ℝ) : Φ t x ≠ z := fun h => hx (by
  have := F.fix hz (-t)
  rwa [← h, F.back, h] at this)

/-- a constant flow line is a zero -/
private theorem zero_of_fix (F : CF X Φ) {z : ℂ} (h : ∀ t, Φ t z = z) : X z = 0 := by
  have h1 := F.d 0 z
  rw [F.zero, show (fun s => Φ s z) = fun _ => z from funext h] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- time reversal -/
private theorem neg (F : CF X Φ) : CF (fun z => -X z) (fun t => Φ (-t)) where
  Xs := F.Xs.neg
  sup := F.sup.neg
  s := F.s.comp (contDiff_fst.neg.prodMk contDiff_snd)
  zero x := by simp only [neg_zero]; exact F.zero x
  add s t x := by rw [F.add]; congr 1; ring
  d t x := by
    have := HasDerivAt.scomp (g₁ := fun s => Φ s x) (h := fun s : ℝ => -s) t (F.d (-t) x) (hasDerivAt_neg t)
    rw [neg_one_smul] at this
    exact this
  inj t x := F.inj (-t) x
  push t x := by rw [map_neg, F.push]

private theorem mem_iff (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) {t : ℝ} {x : ℂ} : Φ t x ∈ A ↔ x ∈ A :=
  ⟨fun h => by have := hA (-t) _ h; rwa [F.back] at this, hA t x⟩

private theorem inv_compl (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) : ∀ t, ∀ x ∈ Aᶜ, Φ t x ∈ Aᶜ :=
  fun _ _ hx h => hx ((F.mem_iff hA).1 h)

private theorem inv_closure (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) : ∀ t, ∀ x ∈ closure A, Φ t x ∈ closure A :=
  fun t _ hx => map_mem_closure (F.cx t) hx (hA t)

private theorem inv_interior (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) :
    ∀ t, ∀ x ∈ interior A, Φ t x ∈ interior A := by
  intro t x hx
  have := F.inv_compl (F.inv_closure (F.inv_compl hA)) t x (by rwa [closure_compl, compl_compl])
  rwa [closure_compl, compl_compl] at this

private theorem inv_frontier (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) :
    ∀ t, ∀ x ∈ frontier A, Φ t x ∈ frontier A := fun t x hx =>
  ⟨F.inv_closure hA t x hx.1, F.inv_compl (F.inv_interior hA) t x hx.2⟩

/-- the orbit of a point -/
private def orb (_ : CF X Φ) (x : ℂ) : Set ℂ := range fun t => Φ t x

private theorem mem_orb (F : CF X Φ) (x : ℂ) : x ∈ F.orb x := ⟨0, F.zero x⟩

private theorem orb_inv (F : CF X Φ) (x : ℂ) : ∀ t, ∀ y ∈ F.orb x, Φ t y ∈ F.orb x := by
  rintro t _ ⟨s, rfl⟩
  exact ⟨t + s, (F.add _ _ _).symm⟩

private theorem orb_sub (F : CF X Φ) {A : Set ℂ} (hA : ∀ t, ∀ x ∈ A, Φ t x ∈ A) {x : ℂ} (hx : x ∈ A) : F.orb x ⊆ A := by
  rintro _ ⟨t, rfl⟩; exact hA t x hx

private theorem orb_eq (F : CF X Φ) {x y : ℂ} (h : y ∈ F.orb x) : F.orb y = F.orb x := by
  obtain ⟨t, rfl⟩ := h
  refine Subset.antisymm (F.orb_sub (F.orb_inv x) ⟨t, rfl⟩) (F.orb_sub (F.orb_inv _) ⟨-t, F.back t x⟩)

private theorem orb_disj (F : CF X Φ) {x y : ℂ} (h : y ∉ F.orb x) : Disjoint (F.orb x) (F.orb y) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  exact h (by rw [← F.orb_eq h1, F.orb_eq h2]; exact F.mem_orb y)

private theorem orb_conn (F : CF X Φ) (x : ℂ) : IsConnected (F.orb x) := isConnected_range (F.ct x)

end CF

/-- A periodic nonconstant point. -/
private def CPer (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (x : ℂ) : Prop := X x ≠ 0 ∧ ∃ T > 0, Φ T x = x

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem per_add (F : CF X Φ) {x : ℂ} {T : ℝ} (h : Φ T x = x) (t : ℝ) : Φ (t + T) x = Φ t x := by
  rw [← F.add, h]

private theorem per_int (F : CF X Φ) {x : ℂ} {T : ℝ} (h : Φ T x = x) (n : ℤ) (t : ℝ) : Φ (t + n * T) x = Φ t x := by
  have h1 : Function.Periodic (fun t => Φ t x) T := fun t => F.per_add h t
  simpa using h1.int_mul n t

private theorem per_orb (F : CF X Φ) {x y : ℂ} (h : CPer X Φ x) (hy : y ∈ F.orb x) : CPer X Φ y := by
  obtain ⟨h0, T, hT, hx⟩ := h
  obtain ⟨t, rfl⟩ := hy
  exact ⟨F.ne_zero h0 t, T, hT, by simp only [F.add]; rw [add_comm, F.per_add hx]⟩

private theorem orb_eq_image (F : CF X Φ) {x : ℂ} {T : ℝ} (hT : 0 < T) (h : Φ T x = x) :
    F.orb x = (fun t => Φ t x) '' Icc 0 T := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  obtain ⟨y, hy, he⟩ := (show Function.Periodic (fun t => Φ t x) T from fun t => F.per_add h t).exists_mem_Ico₀ hT t
  exact ⟨y, Ico_subset_Icc_self hy, he.symm⟩

private theorem orb_cpt (F : CF X Φ) {x : ℂ} (h : CPer X Φ x) : IsCompact (F.orb x) := by
  obtain ⟨-, T, hT, hx⟩ := h
  rw [F.orb_eq_image hT hx]
  exact isCompact_Icc.image (F.ct x)

/-- a regular point with arbitrarily small nonzero return times does not exist -/
private theorem no_small (F : CF X Φ) {x : ℂ} (hx : X x ≠ 0) : ∃ ε > 0, ∀ t, 0 < |t| → |t| < ε → Φ t x ≠ x := by
  have h1 := (F.d 0 x).eventually_ne (c := x) (by rw [F.zero]; exact hx)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨ε, hε, fun t h0 ht => hb (by simpa [Real.dist_eq] using ht) (by simpa using abs_pos.1 h0)⟩

/-- the least period -/
private theorem min_per (F : CF X Φ) {x : ℂ} (h : CPer X Φ x) :
    ∃ T > 0, Φ T x = x ∧ ∀ s t, Φ s x = Φ t x → ∃ n : ℤ, s = t + n * T := by
  obtain ⟨h0, T₁, hT₁, hx⟩ := h
  obtain ⟨ε, hε, hsm⟩ := F.no_small h0
  let G : AddSubgroup ℝ :=
    { carrier := {t | Φ t x = x}
      zero_mem' := F.zero x
      add_mem' := fun {a b} ha hb => by
        change Φ (a + b) x = x
        rw [← F.add, show Φ b x = x from hb]; exact ha
      neg_mem' := fun {a} ha => by
        change Φ (-a) x = x
        have : Φ a x = x := ha
        conv_lhs => rw [← this]
        exact F.back a x }
  have hdisc : ¬ Dense (G : Set ℝ) := by
    intro hd
    obtain ⟨y, hyG, hy⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hε)
    exact hsm y (by rw [abs_of_pos hy.1]; exact hy.1) (by rw [abs_of_pos hy.1]; exact hy.2) hyG
  obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic G).resolve_left hdisc
  have hmem : ∀ t, Φ t x = x ↔ ∃ n : ℤ, n • a = t := fun t => by
    have : t ∈ G ↔ t ∈ AddSubgroup.closure {a} := by rw [ha]
    rw [AddSubgroup.mem_closure_singleton] at this
    exact this
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := (hmem T₁).1 hx
    simp at hn; linarith
  have hp : ∀ s t, Φ s x = Φ t x → Φ (s - t) x = x := fun s t h => F.eq_iff.1 h
  refine ⟨|a|, abs_pos.2 ha0, ?_, fun s t hst => ?_⟩
  · rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem a).2 ⟨1, one_smul _ _⟩
    · exact (hmem (-a)).2 ⟨-1, by simp⟩
  · obtain ⟨n, hn⟩ := (hmem _).1 (hp s t hst)
    rw [zsmul_eq_mul] at hn
    rcases abs_choice a with h | h <;> rw [h]
    · exact ⟨n, by linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The area form of the plane. -/
private def om (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private theorem om_self (a : ℂ) : om a a = 0 := by unfold om; ring
private theorem om_I (a : ℂ) : om a (Complex.I * a) = Complex.normSq a := by
  simp [om, Complex.normSq_apply]
private theorem om_add_right (a b c : ℂ) : om a (b + c) = om a b + om a c := by simp [om]; ring
private theorem om_smul_right (a b : ℂ) (t : ℝ) : om a (t • b) = t * om a b := by simp [om]; ring
private theorem om_smul_left (a b : ℂ) (t : ℝ) : om (t • a) b = t * om a b := by simp [om]; ring
private theorem om_anti (a b : ℂ) : om a b = -om b a := by unfold om; ring
private theorem om_exp (x w v : ℂ) : om x w • v = om v w • x + om x v • w := by
  apply Complex.ext <;> simp [om] <;> ring

private theorem om_map (A : ℂ →L[ℝ] ℂ) (a b : ℂ) : om (A a) (A b) = om (A 1) (A Complex.I) * om a b := by
  have h : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
  rw [h a, h b]
  simp [om]; ring

private theorem om_ne_zero {A : ℂ →L[ℝ] ℂ} (hA : Function.Injective A) : om (A 1) (A Complex.I) ≠ 0 := by
  intro h
  have h1 := om_exp (A 1) (A Complex.I) (A 1)
  have h2 := om_exp (A Complex.I) (A 1) (A Complex.I)
  have h0 := (injective_iff_map_eq_zero A).1 hA
  have h3 : A 1 ≠ 0 := fun h => one_ne_zero (h0 _ h)
  -- a relation between `A 1` and `A I`
  have key : ∀ a b : ℝ, a • A 1 + b • A Complex.I = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have : (a • (1 : ℂ) + b • Complex.I) = 0 := h0 _ (by rw [map_add, map_smul, map_smul]; exact hab)
    exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
  have k1 := key (-(A Complex.I).re) ((A 1).re) (by
    apply Complex.ext
    · simp; ring
    · simp [om] at h ⊢; linarith)
  have k2 := key (-(A Complex.I).im) ((A 1).im) (by
    apply Complex.ext
    · simp [om] at h ⊢; linarith
    · simp; ring)
  exact h3 (Complex.ext k1.2 k2.2)

private theorem om_cont {T : Type*} [TopologicalSpace T] {f g : T → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => om (f t) (g t) :=
  ((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hg)).sub
    ((Complex.continuous_im.comp hf).mul (Complex.continuous_re.comp hg))

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem Dcont (F : CF X Φ) (v : ℂ) : Continuous fun p : ℝ × ℂ => fderiv ℝ (Φ p.1) p.2 v := by
  have h1 : ∀ p : ℝ × ℂ, fderiv ℝ (Φ p.1) p.2 v = fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) p (0, v) := by
    rintro ⟨t, x⟩
    have a := (F.s.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      (f := fun x : ℂ => (t, x)) (hasFDerivAt_prodMk_right t x)
    rw [show fderiv ℝ (Φ t) x = _ from a.fderiv]
    simp
  simp_rw [h1]
  exact (F.s.continuous_fderiv (by simp)).clm_apply continuous_const

/-- the Jacobian of the time map -/
private noncomputable def J (_ : CF X Φ) (t : ℝ) (x : ℂ) : ℝ := om (fderiv ℝ (Φ t) x 1) (fderiv ℝ (Φ t) x Complex.I)

private theorem Jcont (F : CF X Φ) : Continuous fun p : ℝ × ℂ => F.J p.1 p.2 := om_cont (F.Dcont 1) (F.Dcont Complex.I)

private theorem J_pos (F : CF X Φ) (t : ℝ) (x : ℂ) : 0 < F.J t x := by
  have hc : Continuous fun t => F.J t x := F.Jcont.comp (continuous_id.prodMk continuous_const)
  have hne : ∀ t, F.J t x ≠ 0 := fun t => om_ne_zero (F.inj t x)
  have h0 : F.J 0 x = 1 := by
    have : Φ 0 = id := funext F.zero
    simp [J, this, om]
  by_contra hcon
  push Not at hcon
  have h1 := mem_range_of_exists_le_of_exists_ge hc ⟨t, hcon⟩ ⟨0, by rw [h0]; exact zero_le_one⟩
  obtain ⟨s, hs⟩ := h1
  exact hne s hs

private theorem om_D (F : CF X Φ) (t : ℝ) (x a b : ℂ) :
    om (fderiv ℝ (Φ t) x a) (fderiv ℝ (Φ t) x b) = F.J t x * om a b := om_map _ a b

private theorem om_push (F : CF X Φ) (t : ℝ) (x v : ℂ) :
    om (X (Φ t x)) (fderiv ℝ (Φ t) x v) = F.J t x * om (X x) v := by
  rw [← F.push, F.om_D]

/-- the straight transversal at `p` -/
private noncomputable def _root_.FiniteEnergyPlane.sec (X : ℂ → ℂ) (p : ℂ) (u : ℝ) : ℂ := p + u • (Complex.I * X p)

private theorem _root_.FiniteEnergyPlane.sec_zero (X : ℂ → ℂ) (p : ℂ) : sec X p 0 = p := by simp [sec]

private theorem _root_.FiniteEnergyPlane.sec_smooth (X : ℂ → ℂ) (p : ℂ) : ContDiff ℝ ∞ (sec X p) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem _root_.FiniteEnergyPlane.sec_d (X : ℂ → ℂ) (p : ℂ) (u : ℝ) : HasDerivAt (sec X p) (Complex.I * X p) u := by
  have := ((hasDerivAt_id u).smul_const (Complex.I * X p)).const_add p
  rw [one_smul] at this; exact this

/-- the flow map along a transversal -/
private noncomputable def E (_ : CF X Φ) (p : ℂ) (q : ℝ × ℝ) : ℂ := Φ q.1 (sec X p q.2)

private theorem E_smooth (F : CF X Φ) (p : ℂ) : ContDiff ℝ ∞ (F.E p) :=
  F.s.comp (contDiff_fst.prodMk ((sec_smooth X p).comp contDiff_snd))

private theorem E_d (F : CF X Φ) (p : ℂ) (q w : ℝ × ℝ) : fderiv ℝ (F.E p) q w =
    w.1 • X (F.E p q) + w.2 • fderiv ℝ (Φ q.1) (sec X p q.2) (Complex.I * X p) := by
  have hd := ((F.E_smooth p).differentiable (by simp) q).hasFDerivAt
  have h1 : fderiv ℝ (F.E p) q (1, 0) = X (F.E p q) := by
    have a : HasDerivAt (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
    exact (hd.comp_hasDerivAt q.1 (f := fun s : ℝ => ((s, q.2) : ℝ × ℝ)) a).unique (F.d q.1 (sec X p q.2))
  have h2 : fderiv ℝ (F.E p) q (0, 1) = fderiv ℝ (Φ q.1) (sec X p q.2) (Complex.I * X p) := by
    have a : HasDerivAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) (0, 1) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id q.2)
    exact (hd.comp_hasDerivAt q.2 (f := fun s : ℝ => ((q.1, s) : ℝ × ℝ)) a).unique
      (((F.sx q.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q.2 (sec_d X p q.2))
  rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, map_smul, h1, h2]
  simp

/-- the transversal is transverse at `u` -/
private noncomputable def _root_.FiniteEnergyPlane.trv (X : ℂ → ℂ) (p : ℂ) (u : ℝ) : ℝ := om (X (sec X p u)) (Complex.I * X p)

private theorem om_E (F : CF X Φ) (p : ℂ) (q w : ℝ × ℝ) :
    om (X (F.E p q)) (fderiv ℝ (F.E p) q w) = w.2 * (F.J q.1 (sec X p q.2) * trv X p q.2) := by
  rw [F.E_d, om_add_right, om_smul_right, om_smul_right, om_self, mul_zero, zero_add]
  congr 1
  exact F.om_push _ _ _

private theorem E_inj (F : CF X Φ) {p : ℂ} {q : ℝ × ℝ} (h : trv X p q.2 ≠ 0) : Function.Injective (fderiv ℝ (F.E p) q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 := F.om_E p q w
  rw [hw, show om (X (F.E p q)) 0 = 0 by simp [om]] at h1
  have h2 : w.2 = 0 := (mul_eq_zero.1 h1.symm).resolve_right (mul_ne_zero (F.J_pos _ _).ne' h)
  have h3 := F.E_d p q w
  rw [hw, h2, zero_smul, add_zero] at h3
  have h4 : X (F.E p q) ≠ 0 := F.ne_zero (fun h0 => h (by simp [trv, h0, om])) q.1
  exact Prod.ext ((smul_eq_zero.1 h3.symm).resolve_right h4) h2

private theorem _root_.FiniteEnergyPlane.trv_cont {X : ℂ → ℂ} (hX : Continuous X) (p : ℂ) : Continuous (trv X p) :=
  om_cont (hX.comp (sec_smooth X p).continuous) continuous_const

private theorem _root_.FiniteEnergyPlane.trv_zero {X : ℂ → ℂ} {p : ℂ} (hp : X p ≠ 0) : 0 < trv X p 0 := by
  rw [trv, sec_zero, om_I]; exact Complex.normSq_pos.2 hp

/-- The flow box at a regular point. -/
private theorem box (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) : ∃ h : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
    (∀ q, h q = F.E p q) ∧ (0 : ℝ × ℝ) ∈ h.source ∧ ContDiffOn ℝ ∞ h.symm h.target ∧
      ∀ q ∈ h.source, 0 < trv X p q.2 := by
  have heq : ∀ q : ℝ × ℝ, 0 < trv X p q.2 → ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, (L : ℝ × ℝ →L[ℝ] ℂ) = fderiv ℝ (F.E p) q := by
    intro q hq
    have hi := F.E_inj (p := p) (q := q) hq.ne'
    have hr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ (F.E p) q : ℝ × ℝ →ₗ[ℝ] ℂ) hi hr).toContinuousLinearEquiv, ?_⟩
    ext w <;> rfl
  have h0 : 0 < trv X p (0 : ℝ × ℝ).2 := trv_zero hp
  obtain ⟨L, hL⟩ := heq 0 h0
  have hs : HasStrictFDerivAt (F.E p) (L : ℝ × ℝ →L[ℝ] ℂ) 0 := by
    rw [hL]; exact (F.E_smooth p).contDiffAt.hasStrictFDerivAt (by simp)
  have hop : IsOpen {q : ℝ × ℝ | 0 < trv X p q.2} :=
    isOpen_lt continuous_const ((trv_cont F.Xs.continuous p).comp continuous_snd)
  refine ⟨(hs.toOpenPartialHomeomorph (F.E p)).restrOpen _ hop, fun q => rfl,
    ⟨hs.mem_toOpenPartialHomeomorph_source, h0⟩, ?_, fun q hq => hq.2⟩
  intro z hz
  set h := (hs.toOpenPartialHomeomorph (F.E p)).restrOpen _ hop with hh
  have hq := h.map_target hz
  obtain ⟨L', hL'⟩ := heq _ hq.2
  refine (h.contDiffAt_symm hz (f₀' := L') ?_ ?_).contDiffWithinAt
  · rw [hL']; exact ((F.E_smooth p).differentiable (by simp) _).hasFDerivAt
  · exact (F.E_smooth p).contDiffAt

/-- The transversal coordinate of a flow box: its derivative is a positive multiple of `om X`. -/
private theorem box_d (F : CF X Φ) {p : ℂ} (h : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (hh : ∀ q, h q = F.E p q)
    (hs : ContDiffOn ℝ ∞ h.symm h.target) (ht : ∀ q ∈ h.source, 0 < trv X p q.2) {z : ℂ} (hz : z ∈ h.target) :
    ∃ c > 0, ∀ v, fderiv ℝ (fun z => (h.symm z).2) z v = c * om (X z) v := by
  set q := h.symm z with hq
  have hqs : q ∈ h.source := h.map_target hz
  have hzq : F.E p q = z := by rw [← hh]; exact h.right_inv hz
  have hsd : DifferentiableAt ℝ h.symm z := (hs.contDiffAt (h.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hEd := ((F.E_smooth p).differentiable (by simp) q).hasFDerivAt
  have hcomp : (fderiv ℝ h.symm z).comp (fderiv ℝ (F.E p) q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h1 : HasFDerivAt (h.symm ∘ F.E p) ((fderiv ℝ h.symm z).comp (fderiv ℝ (F.E p) q)) q := by
      refine HasFDerivAt.comp q ?_ hEd
      rw [hzq]; exact hsd.hasFDerivAt
    refine h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq ?_)
    filter_upwards [h.open_source.mem_nhds hqs] with y hy
    change h.symm (F.E p y) = y
    rw [← hh]; exact h.left_inv hy
  have hsnd : ∀ v, fderiv ℝ (fun z => (h.symm z).2) z v = (fderiv ℝ h.symm z v).2 := fun v => by
    rw [show (fun z => (h.symm z).2) = Prod.snd ∘ h.symm from rfl, fderiv_comp z differentiableAt_snd hsd]
    simp [fderiv_snd]
  have hm : 0 < F.J q.1 (sec X p q.2) * trv X p q.2 := mul_pos (F.J_pos _ _) (ht q hqs)
  refine ⟨(F.J q.1 (sec X p q.2) * trv X p q.2)⁻¹, inv_pos.2 hm, fun v => ?_⟩
  -- write `v` as an image
  have hsurj : ∃ w, fderiv ℝ (F.E p) q w = v := by
    have hi := F.E_inj (p := p) (q := q) (ht q hqs).ne'
    have hr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := (fderiv ℝ (F.E p) q : ℝ × ℝ →ₗ[ℝ] ℂ))).1 hi v
  obtain ⟨w, rfl⟩ := hsurj
  have h1 : fderiv ℝ h.symm z (fderiv ℝ (F.E p) q w) = w := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L w) hcomp
  have h2 := F.om_E p q w
  rw [hzq] at h2
  rw [hsnd, h1, h2, mul_comm w.2, inv_mul_cancel_left₀ hm.ne']

end CF

end FiniteEnergyPlane

set_option autoImplicit false


namespace FiniteEnergyPlane

open Metric Set Filter Topology

/-- `Ω` and `O` are the inside and the outside of the closed curve `C`. -/
private structure Ins (C Ω O : Set ℂ) : Prop where
  o : IsOpen Ω
  o' : IsOpen O
  c : IsConnected Ω
  c' : IsConnected O
  b : Bornology.IsBounded Ω
  b' : ¬ Bornology.IsBounded O
  dj : Disjoint Ω O
  un : Ω ∪ O = Cᶜ
  fr : frontier Ω = C
  fr' : frontier O = C

/-- The Jordan curve theorem for closed curves given on the line. -/
private theorem ins_exists (c : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hc : Continuous c) (hp : ∀ t, c (t + T) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n * T) : ∃ Ω O, Ins (range c) Ω O := by
  haveI : Fact (0 < T) := ⟨hT⟩
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hper : Function.Periodic c T := hp
  let g : AddCircle T → ℂ := hper.lift
  have hg : Continuous g := continuous_coinduced_dom.2 hc
  have hgi : Function.Injective g := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | _ a => ?_
    induction b using QuotientAddGroup.induction_on with | _ b => ?_
    intro h
    obtain ⟨n, hn⟩ := hi a b h
    rw [hn]
    refine (QuotientAddGroup.eq.2 ?_).symm
    exact ⟨n, by simp⟩
  have hgr : range g = range c := by
    ext z; constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ a => exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨(a : AddCircle T), rfl⟩
  let κ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun x => ⟨ι.symm x.1, by
    change ι.symm x.1 ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩
  have hκ : Continuous κ := (ι.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hκi : Function.Injective κ := fun x y h => Subtype.ext (ι.symm.injective (congrArg Subtype.val h))
  have hκs : Function.Surjective κ := fun w => ⟨⟨ι w.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact w.norm_coe⟩, Subtype.ext (by simp [κ])⟩
  let H : AddCircle T ≃ₜ Circle := AddCircle.homeomorphCircle hT.ne'
  let γ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) := fun x => ι (g (H.symm (κ x)))
  have hγr : range γ = ι '' range c := by
    rw [← hgr]
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := hκs (H a)
      exact ⟨x, by simp [γ, hx]⟩
  obtain ⟨Ω, O, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := JordanCurve.jordan_curve_theorem γ
    (ι.continuous.comp (hg.comp (H.symm.continuous.comp hκ)))
    (ι.injective.comp (hgi.comp (H.symm.injective.comp hκi)))
  have hpre : ∀ A, ι ⁻¹' A = ι.symm '' A := fun A => (ι.toEquiv.symm.image_eq_preimage_symm A).symm
  have hfr : ∀ A, frontier (ι ⁻¹' A) = ι ⁻¹' frontier A := fun A => (ι.toHomeomorph.preimage_frontier A).symm
  have hback : ι ⁻¹' range γ = range c := by rw [hγr, preimage_image_eq _ ι.injective]
  refine ⟨ι ⁻¹' Ω, ι ⁻¹' O, h1.preimage ι.continuous, h2.preimage ι.continuous, ?_, ?_, ?_, fun h => h6 ?_, h7.preimage _,
    ?_, ?_, ?_⟩
  · rw [hpre]; exact h3.image _ ι.symm.continuous.continuousOn
  · rw [hpre]; exact h4.image _ ι.symm.continuous.continuousOn
  · rw [hpre]; exact ι.symm.lipschitz.isBounded_image h5
  · have := ι.lipschitz.isBounded_image h
    rwa [image_preimage_eq _ ι.surjective] at this
  · rw [← preimage_union, h8, preimage_compl, hback]
  · rw [hfr, h9, hback]
  · rw [hfr, h10, hback]

namespace Ins

variable {C Ω O : Set ℂ}

private theorem cl (h : Ins C Ω O) : closure Ω = Ω ∪ C := by
  rw [closure_eq_self_union_frontier, h.fr]

private theorem cl' (h : Ins C Ω O) : closure O = O ∪ C := by
  rw [closure_eq_self_union_frontier, h.fr']

private theorem disjC (h : Ins C Ω O) : Disjoint Ω C := by
  have : Ω ⊆ Cᶜ := h.un ▸ subset_union_left
  exact disjoint_left.2 fun x hx hc => this hx hc

private theorem disjC' (h : Ins C Ω O) : Disjoint O C := by
  have : O ⊆ Cᶜ := h.un ▸ subset_union_right
  exact disjoint_left.2 fun x hx hc => this hx hc

private theorem tri (h : Ins C Ω O) (z : ℂ) : z ∈ Ω ∨ z ∈ C ∨ z ∈ O := by
  by_cases hz : z ∈ C
  · exact Or.inr (Or.inl hz)
  · have : z ∈ Ω ∪ O := h.un ▸ hz
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

private theorem compl_cl (h : Ins C Ω O) : (closure Ω)ᶜ = O := by
  rw [h.cl]
  ext z; constructor
  · intro hz
    rcases h.tri z with h1 | h1 | h1
    · exact absurd (Or.inl h1) hz
    · exact absurd (Or.inr h1) hz
    · exact h1
  · rintro hz (h1 | h1)
    · exact disjoint_left.1 h.dj h1 hz
    · exact disjoint_left.1 h.disjC' hz h1

private theorem cpt (h : Ins C Ω O) : IsCompact (closure Ω) := h.b.isCompact_closure

private theorem side (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) : A ⊆ Ω ∨ A ⊆ O :=
  hA.subset_or_subset h.o h.o' h.dj (by rw [h.un]; exact fun x hx hc => disjoint_left.1 hd hx hc)

private theorem sub_in (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) {x : ℂ} (hx : x ∈ A)
    (hxΩ : x ∈ Ω) : A ⊆ Ω :=
  (h.side hA hd).resolve_right fun h1 => disjoint_left.1 h.dj hxΩ (h1 hx)

private theorem sub_out (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) {x : ℂ} (hx : x ∈ A)
    (hxΩ : x ∈ O) : A ⊆ O :=
  (h.side hA hd).resolve_left fun h1 => disjoint_left.1 h.dj (h1 hx) hxΩ

private theorem unb (h : Ins C Ω O) {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint A C) (hb : ¬ Bornology.IsBounded A) : A ⊆ O :=
  (h.side hA hd).resolve_left fun h1 => hb (h.b.subset h1)

private theorem sub_ball (h : Ins C Ω O) {r : ℝ} (hC : C ⊆ ball 0 r) : closure Ω ⊆ ball 0 r := by
  rw [h.cl]
  refine union_subset (fun z hz => ?_) hC
  by_contra hcon
  have hzr : r ≤ ‖z‖ := by simpa using hcon
  set A : Set ℂ := (fun s : ℝ => s • z) '' Ici 1 with hA
  have hAc : IsPreconnected A := isPreconnected_Ici.image _ (by fun_prop)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hzr
    obtain ⟨w, hw⟩ : (frontier Ω).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 he) with h1 | h1
      · exact h.c.nonempty.ne_empty h1
      · exact NormedSpace.unbounded_univ ℝ ℂ (h1 ▸ h.b)
    rw [h.fr] at hw
    have := mem_ball_zero_iff.1 (hC hw)
    linarith [norm_nonneg w]
  have hd : Disjoint A C := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hw
    have h1 := mem_ball_zero_iff.1 (hC hw)
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)] at h1
    nlinarith [norm_nonneg z, show (1 : ℝ) ≤ s from hs]
  have hsub := h.sub_in hAc hd ⟨1, le_refl (1 : ℝ), one_smul _ _⟩ hz
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (h.b.subset hsub)
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 := hB _ ⟨max 1 ((B + 1) / ‖z‖), mem_Ici.2 (le_max_left _ _), rfl⟩
  simp only at h1
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
  have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 ((B + 1) / ‖z‖)) hzp.le
  rw [div_mul_cancel₀ _ hzp.ne'] at h2
  linarith

/-- nested closed curves -/
private theorem nest {C' Ω' O' : Set ℂ} (h : Ins C Ω O) (h' : Ins C' Ω' O') (hs : C' ⊆ closure Ω) : closure Ω' ⊆ closure Ω := by
  have h1 : O ⊆ O' := h'.unb h.c'.isPreconnected (disjoint_left.2 fun x hx hc => by
    have := hs hc
    rw [← h.compl_cl] at hx; exact hx this) h.b'
  rw [← compl_subset_compl, h.compl_cl, h'.compl_cl]; exact h1

private theorem nest_open {C' Ω' O' : Set ℂ} (h : Ins C Ω O) (h' : Ins C' Ω' O') (hs : C' ⊆ closure Ω) : Ω' ⊆ Ω := by
  have h1 := h.nest h' hs
  have h2 : Ω' ⊆ interior (closure Ω) := h'.o.subset_interior_iff.2 (subset_closure.trans h1)
  intro x hx
  have h3 := h2 hx
  rcases h.tri x with h4 | h4 | h4
  · exact h4
  · -- points of `C` are limits of the outside
    have : x ∈ closure O := by rw [h.cl']; exact Or.inr h4
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 this _ isOpen_interior h3
    rw [← h.compl_cl] at hyO
    exact absurd (interior_subset hy) hyO
  · rw [← h.compl_cl] at h4; exact absurd (interior_subset h3) h4

private theorem unique {Ω' O' : Set ℂ} (h : Ins C Ω O) (h' : Ins C Ω' O') : Ω' = Ω :=
  Subset.antisymm (h.nest_open h' (by rw [h.cl]; exact subset_union_right))
    (h'.nest_open h (by rw [h'.cl]; exact subset_union_right))

end Ins

/-- A bounded domain with a Jordan curve as frontier is the inside of the curve. -/
private theorem Ins.of_fr {C Ω₀ O₀ Ω : Set ℂ} (hI : Ins C Ω₀ O₀) (ho : IsOpen Ω) (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω) (hf : frontier Ω = C) : Ins C Ω O₀ := by
  have hd : Disjoint Ω C := by rw [← hf]; exact (disjoint_frontier_iff_isOpen.2 ho).symm
  have key : ∀ S : Set ℂ, IsPreconnected S → Disjoint S C → Ω ⊆ S → S ⊆ Ω := fun S hS hSC hΩS => by
    obtain ⟨x, hx⟩ := hc.nonempty
    refine hS.subset_of_closure_inter_subset ho ⟨x, hΩS hx, hx⟩ fun y hy => ?_
    by_contra hyΩ
    have : y ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hy.1, hyΩ⟩
    rw [hf] at this
    exact disjoint_left.1 hSC hy.2 this
  rcases hI.side hc.isPreconnected hd with h | h
  · rw [Subset.antisymm h (key _ hI.c.isPreconnected hI.disjC h)]; exact hI
  · exact absurd (hb.subset (key _ hI.c'.isPreconnected hI.disjC' h)) hI.b'

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- The inside and outside of a periodic orbit. -/
private theorem ins (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) : ∃ Ω O, Ins (F.orb p) Ω O := by
  obtain ⟨T, hT, hTp, hi⟩ := F.min_per hp
  exact ins_exists (fun t => Φ t p) T hT (F.ct p) (F.per_add hTp) hi

private theorem in_inv (F : CF X Φ) {C Ω O : Set ℂ} (h : Ins C Ω O) (hC : ∀ t, ∀ x ∈ C, Φ t x ∈ C) :
    ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω := fun t x hx =>
  h.sub_in (F.orb_conn x).isPreconnected (by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ h1
    exact disjoint_left.1 h.disjC hx ((F.mem_iff hC).1 h1)) (F.mem_orb x) hx ⟨t, rfl⟩

private theorem out_inv (F : CF X Φ) {C Ω O : Set ℂ} (h : Ins C Ω O) (hC : ∀ t, ∀ x ∈ C, Φ t x ∈ C) :
    ∀ t, ∀ x ∈ O, Φ t x ∈ O := fun t x hx =>
  h.sub_out (F.orb_conn x).isPreconnected (by
    rw [disjoint_left]
    rintro _ ⟨s, rfl⟩ h1
    exact disjoint_left.1 h.disjC' hx ((F.mem_iff hC).1 h1)) (F.mem_orb x) hx ⟨t, rfl⟩

/-- A box of the flow box chart. -/
private theorem box_ball (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) : ∃ (h : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (δ : ℝ), 0 < δ ∧
    (∀ q, h q = F.E p q) ∧ ContDiffOn ℝ ∞ h.symm h.target ∧ (∀ q ∈ h.source, 0 < trv X p q.2) ∧
      ∀ s u : ℝ, |s| < δ → |u| < δ → (s, u) ∈ h.source := by
  obtain ⟨h, h1, h2, h3, h4⟩ := F.box hp
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h.open_source _ h2
  exact ⟨h, δ, hδ, h1, h3, h4, fun s u hs hu => hb (by simp [Prod.dist_eq, Real.dist_eq, hs, hu])⟩

/-- near `p` the transversal meets the closed orbit only at `p` -/
private theorem sec_off (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) : ∃ ε > 0, ∀ u, |u| < ε → sec X p u ∈ F.orb p → u = 0 := by
  obtain ⟨T, hT, hTp, hi⟩ := F.min_per hp
  obtain ⟨h, δ, hδ, hh, -, -, hb⟩ := F.box_ball hp.1
  have hK : IsCompact ((fun t => Φ t p) '' Icc (δ / 2) (T - δ / 2)) := isCompact_Icc.image (F.ct p)
  have hpK : p ∉ (fun t => Φ t p) '' Icc (δ / 2) (T - δ / 2) := by
    rintro ⟨t, ht, he⟩
    obtain ⟨n, hn⟩ := hi t 0 (by simp only at he; rw [he, F.zero])
    rw [zero_add] at hn
    have h1 : (0 : ℝ) < n := by
      by_contra hc; push Not at hc
      nlinarith [ht.1]
    have h2 : (n : ℝ) < 1 := by
      by_contra hc; push Not at hc
      nlinarith [ht.2]
    have h3 : 0 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), sec X p u ∈ ((fun t => Φ t p) '' Icc (δ / 2) (T - δ / 2))ᶜ := by
    refine (sec_smooth X p).continuous.continuousAt.eventually ?_
    rw [sec_zero]; exact hK.isClosed.isOpen_compl.mem_nhds hpK
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε δ, lt_min hε hδ, fun u hu' hmem => ?_⟩
  have h1 := hu (y := u) (by simpa using hu'.trans_le (min_le_left _ _))
  have hud := hu'.trans_le (min_le_right ε δ)
  rw [F.orb_eq_image hT hTp] at hmem
  obtain ⟨t, ht, he⟩ := hmem
  have key : ∀ s : ℝ, |s| < δ → Φ s p = sec X p u → u = 0 := by
    intro s hs he
    have h3 : h (s, 0) = h (0, u) := by
      rw [hh, hh]; simp only [E, sec_zero, F.zero]; exact he
    have := h.injOn (hb s 0 hs (by simpa using hδ)) (hb 0 u (by simpa using hδ) hud) h3
    exact (congrArg Prod.snd this).symm
  by_cases h2 : t < δ / 2
  · exact key t (by rw [abs_of_nonneg ht.1]; linarith) he
  by_cases h3 : T - δ / 2 < t
  · refine key (t - T) (by rw [abs_lt]; constructor <;> linarith [ht.2]) ?_
    rw [← he]
    have := F.per_add hTp (t - T)
    rw [sub_add_cancel] at this; exact this.symm
  · exact absurd ⟨t, ⟨not_lt.1 h2, not_lt.1 h3⟩, he⟩ h1

/-- the points on orbits through a piece of the transversal form a neighbourhood of the closed orbit -/
private theorem sat_nhds (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ F.orb p ⊆ V ∧ ∀ z ∈ V, ∃ s u, |u| < ε ∧ Φ s (sec X p u) = z := by
  obtain ⟨h, h1, h2, -, -⟩ := F.box hp
  set A : Set ℂ := {z | ∃ s u, |u| < ε ∧ Φ s (sec X p u) = z} with hA
  have hAi : ∀ t, ∀ x ∈ A, Φ t x ∈ A := by
    rintro t _ ⟨s, u, hu, rfl⟩
    exact ⟨t + s, u, hu, (F.add _ _ _).symm⟩
  have hpA : p ∈ interior A := by
    rw [mem_interior_iff_mem_nhds]
    have hU : (univ ×ˢ ball (0 : ℝ) ε) ∈ 𝓝 (0 : ℝ × ℝ) := prod_mem_nhds univ_mem (ball_mem_nhds _ hε)
    have := h.image_mem_nhds h2 hU
    rw [h1, show F.E p 0 = p by simp [E, sec_zero, F.zero]] at this
    refine mem_of_superset this ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1, q.2, by simpa using hq.2, (h1 q).symm⟩
  exact ⟨interior A, isOpen_interior, F.orb_sub (F.inv_interior hAi) hpA, fun z hz => (interior_subset hz : z ∈ A)⟩

/-- one side of the transversal is inside, the other one outside -/
private theorem side (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) :
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ ε > 0, ∀ u, 0 < u → u < ε → sec X p (ς * u) ∈ Ω ∧ sec X p (-(ς * u)) ∈ O := by
  obtain ⟨ε, hε, hoff⟩ := F.sec_off hp
  have hΩ := F.in_inv hI (F.orb_inv p)
  have hO := F.out_inv hI (F.orb_inv p)
  have hcase : ∀ s : ℝ, (s = 1 ∨ s = -1) → (∀ u, 0 < u → u < ε → sec X p (s * u) ∈ Ω) ∨ (∀ u, 0 < u → u < ε → sec X p (s * u) ∈ O) := by
    intro s hs
    have h1 : IsPreconnected ((fun u => sec X p (s * u)) '' Ioo 0 ε) :=
      isPreconnected_Ioo.image _ ((sec_smooth X p).continuous.comp (continuous_const.mul continuous_id)).continuousOn
    have h2 : Disjoint ((fun u => sec X p (s * u)) '' Ioo 0 ε) (F.orb p) := by
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hm
      have := hoff (s * u) (by rcases hs with rfl | rfl <;> simp [abs_of_pos hu.1, hu.2]) hm
      rcases hs with rfl | rfl <;> simp at this <;> linarith [hu.1]
    rcases hI.side h1 h2 with h3 | h3
    · exact Or.inl fun u h4 h5 => h3 ⟨u, ⟨h4, h5⟩, rfl⟩
    · exact Or.inr fun u h4 h5 => h3 ⟨u, ⟨h4, h5⟩, rfl⟩
  obtain ⟨V, hVo, hVs, hV⟩ := F.sat_nhds hp.1 hε
  have hpV := hVs (F.mem_orb p)
  have hboth : ∀ (A : Set ℂ), (∀ t, ∀ x ∈ A, Φ t x ∈ A) → (∀ u, 0 < u → u < ε → sec X p (1 * u) ∈ A) →
      (∀ u, 0 < u → u < ε → sec X p (-1 * u) ∈ A) → V ⊆ A ∪ F.orb p := by
    intro A hA h1 h2 z hz
    obtain ⟨s, u, hu, rfl⟩ := hV z hz
    rcases lt_trichotomy u 0 with h | rfl | h
    · left
      have := h2 (-u) (by linarith) (by rw [abs_of_neg h] at hu; exact hu)
      rw [neg_one_mul, neg_neg] at this; exact hA s _ this
    · right; rw [sec_zero]; exact ⟨s, rfl⟩
    · left
      have := h1 u h (by rwa [abs_of_pos h] at hu)
      rw [one_mul] at this; exact hA s _ this
  have hp1 : p ∈ closure Ω := by rw [hI.cl]; exact Or.inr (F.mem_orb p)
  have hp2 : p ∈ closure O := by rw [hI.cl']; exact Or.inr (F.mem_orb p)
  have hno1 : ¬ V ⊆ Ω ∪ F.orb p := fun h => by
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 hp2 V hVo hpV
    rcases h hy with h1 | h1
    · exact disjoint_left.1 hI.dj h1 hyO
    · exact disjoint_left.1 hI.disjC' hyO h1
  have hno2 : ¬ V ⊆ O ∪ F.orb p := fun h => by
    obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 hp1 V hVo hpV
    rcases h hy with h1 | h1
    · exact disjoint_left.1 hI.dj hyO h1
    · exact disjoint_left.1 hI.disjC hyO h1
  rcases hcase 1 (Or.inl rfl) with h1 | h1 <;> rcases hcase (-1) (Or.inr rfl) with h2 | h2
  · exact absurd (hboth Ω hΩ h1 h2) hno1
  · exact ⟨1, Or.inl rfl, ε, hε, fun u hu hu' => ⟨h1 u hu hu', by simpa using h2 u hu hu'⟩⟩
  · exact ⟨-1, Or.inr rfl, ε, hε, fun u hu hu' => ⟨h2 u hu hu', by simpa using h1 u hu hu'⟩⟩
  · exact absurd (hboth O hO h1 h2) hno2

/-- The first-order return to a transversal: `θ` is a (positive or negative) period. -/
private theorem ret (F : CF X Φ) {p : ℂ} (hp : X p ≠ 0) {θ : ℝ} (hθ : Φ θ p = p) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ a b : ℝ → ℝ, ContinuousOn a (Ioo (-ε) ε) ∧ ContinuousOn b (Ioo (-ε) ε) ∧ b 0 = 0 ∧
      ∀ u, |u| < ε → |a u| < η ∧ |b u| < η ∧ Φ (θ - a u) (sec X p u) = sec X p (b u) := by
  obtain ⟨h, δ, hδ, hh, hs, -, hb⟩ := F.box_ball hp
  have h0 : (0 : ℝ × ℝ) ∈ h.source := hb 0 0 (by simpa) (by simpa)
  have hh0 : h 0 = p := by rw [hh]; simp [E, sec_zero, F.zero]
  have hpt : p ∈ h.target := by rw [← hh0]; exact h.map_source h0
  have hs0 : h.symm p = 0 := by rw [← hh0]; exact h.left_inv h0
  set g : ℝ → ℂ := fun u => Φ θ (sec X p u) with hg
  have hgc : Continuous g := (F.cx θ).comp (sec_smooth X p).continuous
  have hg0 : g 0 = p := by simp only [hg, sec_zero, hθ]
  have hcat : ContinuousAt h.symm p := h.continuousAt_symm hpt
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), g u ∈ h.target ∧ h.symm (g u) ∈ ball (0 : ℝ × ℝ) η := by
    refine (hgc.continuousAt.eventually (by rw [hg0]; exact h.open_target.mem_nhds hpt)).and ?_
    have : ContinuousAt (fun u => h.symm (g u)) 0 := ContinuousAt.comp (by rw [hg0]; exact hcat) hgc.continuousAt
    refine this.eventually ?_
    simp only [hg0, hs0]; exact ball_mem_nhds _ hη
  obtain ⟨ε, hε, hu⟩ := Metric.eventually_nhds_iff.1 hev
  have hco : ContinuousOn (fun u => h.symm (g u)) (Ioo (-ε) ε) :=
    h.continuousOn_symm.comp hgc.continuousOn fun u hu' => (hu (by simpa [Real.dist_eq] using abs_lt.2 hu')).1
  refine ⟨ε, hε, fun u => (h.symm (g u)).1, fun u => (h.symm (g u)).2, continuous_fst.comp_continuousOn hco,
    continuous_snd.comp_continuousOn hco, by simp only [hg0, hs0]; rfl, fun u hu' => ?_⟩
  obtain ⟨h1, h2⟩ := hu (y := u) (by simpa [Real.dist_eq] using hu')
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at h2
  refine ⟨by simpa [Real.dist_eq] using h2.1, by simpa [Real.dist_eq] using h2.2, ?_⟩
  have h3 := h.right_inv h1
  rw [hh] at h3
  have h4 : Φ (h.symm (g u)).1 (sec X p (h.symm (g u)).2) = Φ θ (sec X p u) := h3
  rw [eq_comm, F.eq_iff] at h4
  exact h4

/-- Iterating a return map without fixed points: the sequence of returns. -/
private theorem iter_core (F : CF X Φ) {S : ℝ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} {a b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 ε))
    (h : ∀ u, 0 < u → u < ε → |a u| < θ / 2 ∧ 0 < b u ∧ b u < u ∧ Φ (θ - a u) (S u) = S (b u)) {u : ℝ} (hu : 0 < u) (hu' : u < ε) :
    ∃ v τ : ℕ → ℝ, v 0 = u ∧ Antitone v ∧ (∀ n, 0 < v n) ∧ Tendsto v atTop (𝓝 0) ∧ τ 0 = 0 ∧
      ∀ n, ∀ t ≥ τ n, ∃ k ≥ n, ∃ s ∈ Icc (0 : ℝ) (2 * θ), Φ t (S u) = Φ s (S (v k)) := by
  -- the sequence of returns
  set v : ℕ → ℝ := fun n => b^[n] u with hv
  have hv1 : ∀ n, v (n + 1) = b (v n) := fun n => Function.iterate_succ_apply' b n u
  have hvm : ∀ n, 0 < v n ∧ v n < ε := by
    intro n
    induction n with
    | zero => exact ⟨hu, hu'⟩
    | succ n ih => rw [hv1]; obtain ⟨-, h1, h2, -⟩ := h _ ih.1 ih.2; exact ⟨h1, h2.trans ih.2⟩
  have hanti : Antitone v := antitone_nat_of_succ_le fun n => by rw [hv1]; exact (h _ (hvm n).1 (hvm n).2).2.2.1.le
  have hlim : Tendsto v atTop (𝓝 0) := by
    have h1 := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact (hvm n).1.le⟩
    set l := ⨅ n, v n with hl
    have hl0 : 0 ≤ l := le_ciInf fun n => (hvm n).1.le
    rcases hl0.eq_or_lt with h2 | h2
    · rw [← h2] at h1; exact h1
    exfalso
    have hlε : l < ε := (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (hvm n).1.le⟩ 0).trans_lt (hvm 0).2
    have h3 : Tendsto (fun n => b (v n)) atTop (𝓝 (b l)) :=
      ((hb.continuousAt (Ioo_mem_nhds h2 hlε)).tendsto).comp h1
    have h4 : Tendsto (fun n => b (v n)) atTop (𝓝 l) := by
      simp_rw [← hv1]; exact (tendsto_add_atTop_iff_nat 1).2 h1
    exact (h l h2 hlε).2.2.1.ne (tendsto_nhds_unique h3 h4)
  -- the times
  set τ : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, (θ - a (v k)) with hτ
  have hτ1 : ∀ n, τ (n + 1) = τ n + (θ - a (v n)) := fun n => Finset.sum_range_succ _ _
  have hstep : ∀ n, θ / 2 ≤ θ - a (v n) ∧ θ - a (v n) ≤ 2 * θ := fun n => by
    have := abs_lt.1 (h _ (hvm n).1 (hvm n).2).1
    constructor <;> linarith
  have hret : ∀ n, Φ (τ n) (S u) = S (v n) := by
    intro n
    induction n with
    | zero => simp [hτ, hv, F.zero]
    | succ n ih => rw [hτ1, add_comm, ← F.add, ih, hv1]; exact (h _ (hvm n).1 (hvm n).2).2.2.2
  have hτlow : ∀ n : ℕ, n * (θ / 2) ≤ τ n := by
    intro n
    induction n with
    | zero => simp [hτ]
    | succ n ih => rw [hτ1]; push_cast; linarith [(hstep n).1]
  have hτtop : ∀ t : ℝ, ∃ n, t < τ n := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / (θ / 2))
    exact ⟨n, ((div_lt_iff₀ (by linarith)).1 hn).trans_le (hτlow n)⟩
  have hτmono : StrictMono τ := strictMono_nat_of_lt_succ fun n => by rw [hτ1]; linarith [(hstep n).1]
  refine ⟨v, τ, rfl, hanti, fun n => (hvm n).1, hlim, by simp [hτ], fun N t ht => ?_⟩
  -- the last return before `t`
  classical
  have hex := hτtop t
  set m := Nat.find hex with hm
  have hm1 : t < τ m := Nat.find_spec hex
  have hNm : N < m := by
    by_contra hc
    exact absurd (hm1.trans_le (hτmono.monotone (not_lt.1 hc))) (not_lt.2 ht)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk1 : τ k ≤ t := not_lt.1 (Nat.find_min hex (by omega))
  refine ⟨k, by omega, t - τ k, ⟨by linarith, by rw [hk, hτ1] at hm1; linarith [(hstep k).2]⟩, ?_⟩
  rw [← hret, F.add, sub_add_cancel]

/-- Iterating a return map without fixed points: the orbits tend to the closed orbit, uniformly. -/
private theorem iter (F : CF X Φ) {C : Set ℂ} {S : ℝ → ℂ} (hS : Continuous S) (hSC : ∀ t, Φ t (S 0) ∈ C) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : 0 < ε) {a b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 ε))
    (h : ∀ u, 0 < u → u < ε → |a u| < θ / 2 ∧ 0 < b u ∧ b u < u ∧ Φ (θ - a u) (S u) = S (b u)) :
    (∀ u, 0 < u → u < ε → Tendsto (fun t => Φ t (S u)) atTop (𝓝ˢ C)) ∧
      ∀ V ∈ 𝓝ˢ C, ∃ ε' > 0, ∀ u, 0 < u → u < ε' → ∀ t ≥ 0, Φ t (S u) ∈ V := by
  have tube : ∀ V ∈ 𝓝ˢ C, ∃ r > 0, ∀ w, |w| < r → ∀ s ∈ Icc (0 : ℝ) (2 * θ), Φ s (S w) ∈ V := by
    intro V hV
    obtain ⟨V', hV'o, hCV, hV's⟩ := mem_nhdsSet_iff_exists.1 hV
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (2 * θ), Φ s (S w) ∈ V' := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have hc : Continuous fun q : ℝ × ℝ => Φ q.2 (S q.1) := F.cont.comp (continuous_snd.prodMk (hS.comp continuous_fst))
      exact hc.continuousAt.eventually (hV'o.mem_nhds (hCV (hSC s)))
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r, hr, fun w hw s hs => hV's (h1 (by simpa [Real.dist_eq] using hw) s hs)⟩
  constructor
  · intro u hu hu' V hV
    obtain ⟨v, τ, -, hanti, hpos, hlim, -, hk⟩ := F.iter_core hθ hb h hu hu'
    obtain ⟨r, hr, h1⟩ := tube V hV
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hr))
    rw [mem_map, mem_atTop_sets]
    refine ⟨τ N, fun t ht => ?_⟩
    obtain ⟨k, hkN, s, hs, he⟩ := hk N t ht
    change Φ t (S u) ∈ V
    rw [he]
    exact h1 _ (by rw [abs_of_pos (hpos k)]; exact hN k hkN) s hs
  · intro V hV
    obtain ⟨r, hr, h1⟩ := tube V hV
    · refine ⟨min r ε, lt_min hr hε, fun u hu hu' t ht => ?_⟩
      obtain ⟨v, τ, hv0, hanti, hpos, -, hτ0, hk⟩ := F.iter_core hθ hb h hu (hu'.trans_le (min_le_right _ _))
      obtain ⟨k, -, s, hs, he⟩ := hk 0 t (by rw [hτ0]; exact ht)
      rw [he]
      refine h1 _ ?_ s hs
      rw [abs_of_pos (hpos k)]
      exact ((hanti (Nat.zero_le k)).trans_eq hv0).trans_lt (hu'.trans_le (min_le_left _ _))
end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology TeschlODE.Planar
open scoped ContDiff NNReal

/-- cluster points of a curve in a compact set form a connected set -/
private lemma cldp_cluster_conn {l : Filter ℝ} [NeBot l]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) (g : ℝ → ℂ) (hg : Continuous g)
    (K : Set ℂ) (hK : IsCompact K) (hgK : ∀ t, g t ∈ K) :
    IsPreconnected {y | MapClusterPt y l g} := by
  have hcl : IsClosed {y | MapClusterPt y l g} := isClosed_setOf_clusterPt
  have hsub : {y | MapClusterPt y l g} ⊆ K := fun y hy =>
    hK.isClosed.mem_of_mapClusterPt hy (Eventually.of_forall hgK)
  have hc := hK.of_isClosed_subset hcl hsub
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hs ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
  by_contra hne
  have hd : Disjoint ({y | MapClusterPt y l g} ∩ t) ({y | MapClusterPt y l g} ∩ t') := by
    rw [Set.disjoint_left]
    rintro z ⟨hz, hzt⟩ ⟨-, hzt'⟩
    exact hne ⟨z, hz, hzt, hzt'⟩
  obtain ⟨U, V, hU, hV, hUt, hVt, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hc.inter_right ht) (hc.inter_right ht') hd
  have hev : ∀ᶠ s in l, g s ∈ U ∪ V := by
    have h1 := hK.tendsto_nhdsSet_of_mapClusterPt (l := l) (f := g)
      (s' := {y | MapClusterPt y l g}) (Eventually.of_forall hgK) (fun y _ hy => hy)
    refine h1.eventually ((hU.union hV).mem_nhdsSet.2 fun y hy => ?_)
    rcases hs hy with h | h
    · exact Or.inl (hUt ⟨hy, h⟩)
    · exact Or.inr (hVt ⟨hy, h⟩)
  obtain ⟨S, hS, hSs, hSc⟩ := hl _ hev
  have himg : IsPreconnected (g '' S) := hSc.image g hg.continuousOn
  have hfU := (ha.frequently (hU.mem_nhds (hUt ⟨ha, hat⟩))).and_eventually hS
  have hfV := (hb.frequently (hV.mem_nhds (hVt ⟨hb, hbt⟩))).and_eventually hS
  obtain ⟨s₁, h₁, h₁'⟩ := hfU.exists
  obtain ⟨s₂, h₂, h₂'⟩ := hfV.exists
  obtain ⟨z, -, hz⟩ := himg U V hU hV (by rintro _ ⟨s, hs, rfl⟩; exact hSs hs)
    ⟨_, ⟨s₁, h₁', rfl⟩, h₁⟩ ⟨_, ⟨s₂, h₂', rfl⟩, h₂⟩
  exact Set.disjoint_left.1 hUV hz.1 hz.2

private lemma cldp_atTop_conn : ∀ s ∈ (atTop : Filter ℝ), ∃ t ∈ (atTop : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩

private lemma cldp_atBot_conn : ∀ s ∈ (atBot : Filter ℝ), ∃ t ∈ (atBot : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
  exact ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩

/-- coordinates on the plane -/
private noncomputable def cldι : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL

private lemma cldι_zero (z : ℂ) : cldι z 0 = z.re := by simp [cldι]
private lemma cldι_one (z : ℂ) : cldι z 1 = z.im := by simp [cldι]

/-- the field in coordinates -/
private noncomputable def cldf (X : ℂ → ℂ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v => cldι (X (cldι.symm v))

private lemma cldp_deriv (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (s : ℝ) :
    HasDerivAt (fun s => cldι (Φ s x)) (cldf X (cldι (Φ s x))) s := by
  have h := cldι.hasFDerivAt.comp_hasDerivAt s (hΦd s x)
  have e : cldf X (cldι (Φ s x)) = cldι (X (Φ s x)) := by simp [cldf]
  rw [e]; exact h

private lemma cldp_flow (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (t : ℝ) :
    t ∈ lifetime (cldf X) univ (cldι x) ∧ flow (cldf X) univ t (cldι x) = cldι (Φ t x) := by
  have hlt : t ∈ lifetime (cldf X) univ (cldι x) :=
    ⟨univ, fun s => cldι (Φ s x), isOpen_univ, ordConnected_univ, trivial, trivial, by simp [hΦ0],
      fun s _ => ⟨trivial, cldp_deriv X Φ hΦd x s⟩⟩
  refine ⟨hlt, ?_⟩
  obtain ⟨C, hC⟩ := hX.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
  rw [flow, dif_pos hlt]
  obtain ⟨hJ, hJc, h0, ht, hφ0, hφ⟩ := Classical.choose_spec (Classical.choose_spec hlt)
  set J := Classical.choose hlt with hJdef
  set φ := Classical.choose (Classical.choose_spec hlt) with hφdef
  set ψ : ℝ → ℂ := fun s => cldι.symm (φ s) with hψ
  have hψd : ∀ s ∈ J, HasDerivAt ψ (X (ψ s)) s := by
    intro s hs
    have h := cldι.symm.hasFDerivAt.comp_hasDerivAt s (hφ s hs).2
    have e : cldι.symm (cldf X (φ s)) = X (ψ s) := by simp [cldf, hψ]
    rw [← e]; exact h
  have hmin : min 0 t ∈ J := by rcases min_choice 0 t with h | h <;> rw [h] <;> assumption
  have hmax : max 0 t ∈ J := by rcases max_choice 0 t with h | h <;> rw [h] <;> assumption
  obtain ⟨ε, hε, hb1⟩ := Metric.isOpen_iff.1 hJ _ hmin
  obtain ⟨ε', hε', hb2⟩ := Metric.isOpen_iff.1 hJ _ hmax
  have h1 : min 0 t - ε / 2 ∈ J := hb1 (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have h2 : max 0 t + ε' / 2 ∈ J := hb2 (by rw [mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : Icc (min 0 t - ε / 2) (max 0 t + ε' / 2) ⊆ J := hJc.out h1 h2
  have h3 := ODE_solution_unique_of_mem_Icc (v := fun _ => X) (K := C) (s := fun _ => univ)
    (f := ψ) (g := fun s => Φ s x) (t₀ := 0) (a := min 0 t - ε / 2) (b := max 0 t + ε' / 2)
    (fun _ _ => hC.lipschitzOnWith)
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    (fun s hs => (hψd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hψd s (hsub (Ioo_subset_Icc_self hs))) (fun _ _ => trivial)
    (fun s _ => (hΦd s x).continuousAt.continuousWithinAt)
    (fun s _ => hΦd s x) (fun _ _ => trivial)
    (by simp only [hψ]; rw [hφ0, hΦ0]; simp)
    (show t ∈ _ from ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩)
  have h4 : cldι (ψ t) = cldι (Φ t x) := congrArg _ h3
  simpa [hψ] using h4

private lemma cldp_omega (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (σ : Bool) :
    omegaLimitSet (cldf X) univ σ (cldι x) =
      cldι '' {y | MapClusterPt y (if σ then atTop else atBot) (fun t => Φ t x)} := by
  ext v
  constructor
  · rintro ⟨-, u, -, hu, hv⟩
    refine ⟨cldι.symm v, ?_, by simp⟩
    have h1 : Tendsto (fun k => Φ (u k) x) atTop (𝓝 (cldι.symm v)) := by
      have := (cldι.symm.continuous.tendsto v).comp hv
      refine this.congr fun k => ?_
      simp [(cldp_flow X hX hXK Φ hΦ0 hΦd x (u k)).2]
    exact MapClusterPt.of_comp hu h1.mapClusterPt
  · rintro ⟨y, hy, rfl⟩
    have : IsCountablyGenerated (if σ then (atTop : Filter ℝ) else atBot) := by
      split <;> infer_instance
    obtain ⟨u, hy', hu⟩ := MapClusterPt.exists_seq_tendsto hy
    refine ⟨trivial, u, fun k => (cldp_flow X hX hXK Φ hΦ0 hΦd x (u k)).1, hu, ?_⟩
    refine ((cldι.continuous.tendsto y).comp hy').congr fun k => ?_
    exact (cldp_flow X hX hXK Φ hΦ0 hΦd x (u k)).2.symm


/-- a cluster point of a convergent function is its limit -/
private theorem _root_.MapClusterPt.eq_of_tendsto' {ι : Type*} {l : Filter ι} {f : ι → ℂ} {y z : ℂ} (h : MapClusterPt y l f)
    (hz : Tendsto f l (𝓝 z)) : y = z := by
  haveI : NeBot (𝓝 y ⊓ map f l) := h
  exact eq_of_nhds_neBot (this.mono (inf_le_inf_left _ hz))

/-- An attracting zero. -/
private structure Snk (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z : ℂ) : Prop where
  zero : X z = 0
  stab : ∀ U ∈ 𝓝 z, ∀ᶠ x in 𝓝 z, ∀ t ≥ 0, Φ t x ∈ U
  attr : ∀ᶠ x in 𝓝 z, Tendsto (fun t => Φ t x) atTop (𝓝 z)

/-- A repelling zero. -/
private def Src (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z : ℂ) : Prop := Snk (fun z => -X z) (fun t => Φ (-t)) z

/-- A pair of zeros is joined by an orbit. -/
private def Conn (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (y a b : ℂ) : Prop :=
  X y ≠ 0 ∧ Tendsto (fun t => Φ (-t) y) atTop (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b)

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem snk_of_cluster (F : CF X Φ) {z x : ℂ} (h : Snk X Φ z) (hc : MapClusterPt z atTop fun t => Φ t x) :
    Tendsto (fun t => Φ t x) atTop (𝓝 z) := by
  obtain ⟨t, ht⟩ := (hc.frequently h.attr).exists
  have h1 : Tendsto (fun s => Φ (s - t) (Φ t x)) atTop (𝓝 z) := ht.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine h1.congr fun s => ?_
  rw [F.add, sub_add_cancel]

/-- an orbit that comes back to a repelling zero for large times is constant -/
private theorem src_of_cluster (F : CF X Φ) {z x : ℂ} (h : Src X Φ z) (hc : MapClusterPt z atTop fun t => Φ t x) : x = z := by
  by_contra hne
  have hU : ({x} : Set ℂ)ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds (fun h => hne (by simpa using h.symm))
  obtain ⟨t, h1, h2⟩ := ((hc.frequently (h.stab _ hU)).and_eventually (eventually_ge_atTop 0)).exists
  have := h1 t h2
  simp only [F.back] at this
  exact this rfl

private theorem inv_iter (F : CF X Φ) {K : Set ℂ} (hK : ∀ t, ∀ x ∈ K, Φ t x ∈ K) {x : ℂ} (hx : x ∈ K) : ∀ t, Φ t x ∈ K := fun t => hK t x hx

/-- Limits of an orbit in a compact invariant set with finitely many zeros and no connection between saddles. -/
private theorem lim (F : CF X Φ) {K : Set ℂ} (hK : IsCompact K) (hKi : ∀ t, ∀ x ∈ K, Φ t x ∈ K)
    (hfin : {z | z ∈ K ∧ X z = 0}.Finite) (hno : ∀ y ∈ K, ∀ a ∈ K, ∀ b ∈ K, X a = 0 → X b = 0 →
      ¬ Snk X Φ a → ¬ Src X Φ a → ¬ Snk X Φ b → ¬ Src X Φ b → ¬ Conn X Φ y a b) {x : ℂ} (hx : x ∈ K) :
    (∃ z ∈ K, X z = 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z)) ∨
      ∃ y ∈ K, CPer X Φ y ∧ {w | MapClusterPt w atTop fun t => Φ t x} = F.orb y := by
  set S := {y | MapClusterPt y atTop (fun t => Φ t x)} with hS
  have hX1 : ContDiff ℝ 1 X := F.Xs.of_le (by simp)
  have hmem : ∀ t, Φ t x ∈ K := fun t => hKi t x hx
  have hSK : S ⊆ K := fun y hy => hK.isClosed.mem_of_mapClusterPt hy (Eventually.of_forall hmem)
  have hSne : S.Nonempty := by
    obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun t => Φ t x)
      (by rw [le_principal_iff, mem_map]; exact univ_mem' hmem)
    exact ⟨y, hy⟩
  have hSc : IsCompact S := hK.of_isClosed_subset isClosed_setOf_clusterPt hSK
  have hSp : IsPreconnected S := cldp_cluster_conn cldp_atTop_conn _ (F.ct x) K hK hmem
  have hsing : ∀ z, S ⊆ {z} → Tendsto (fun t => Φ t x) atTop (𝓝 z) := fun z hz =>
    hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun w _ hw => hz hw
  have hom : ∀ y σ, omegaLimitSet (cldf X) univ σ (cldι y) =
      cldι '' {w | MapClusterPt w (if σ then atTop else atBot) (fun t => Φ t y)} :=
    fun y σ => cldp_omega X hX1 F.sup Φ F.zero F.d y σ
  have hom1 := hom x true
  simp only [if_true] at hom1
  have hpt := generalized_poincare_bendixson (M := univ) isOpen_univ (f := cldf X)
    ((cldι.contDiff.comp (hX1.comp cldι.symm.contDiff)).contDiffOn) true (x := cldι x) trivial
    (by rw [hom1]; exact hSne.image _) (by rw [hom1]; exact hSc.image cldι.continuous)
    (by rw [hom1]; exact hSp.image _ cldι.continuous.continuousOn)
    (by
      refine (hfin.image cldι).subset ?_
      rintro v ⟨hv, hv0⟩
      rw [hom1] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨y, ⟨hSK hy, by simpa [cldf] using hv0⟩, rfl⟩)
  rw [hom1] at hpt
  rcases hpt with ⟨v, hv0, hv⟩ | ⟨v, ⟨T, hT, -, hTv⟩, hv0, hv⟩ | h
  · left
    obtain ⟨y, rfl⟩ := cldι.surjective v
    have hy0 : X y = 0 := by simpa [cldf] using hv0
    have h1 : S ⊆ {y} := fun w hw => by
      have : cldι w ∈ cldι '' S := ⟨w, hw, rfl⟩
      rw [hv] at this; exact cldι.injective this
    obtain ⟨w, hw⟩ := hSne
    have hwy : w = y := h1 hw
    exact ⟨y, hwy ▸ hSK hw, hy0, hsing y h1⟩
  · right
    obtain ⟨y, rfl⟩ := cldι.surjective v
    rw [(cldp_flow X hX1 F.sup Φ F.zero F.d y T).2] at hTv
    have horb : orbit (cldf X) univ (cldι y) = cldι '' F.orb y := by
      ext w; constructor
      · rintro ⟨t, -, rfl⟩
        exact ⟨Φ t y, ⟨t, rfl⟩, (cldp_flow X hX1 F.sup Φ F.zero F.d y t).2.symm⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, (cldp_flow X hX1 F.sup Φ F.zero F.d y t).1, (cldp_flow X hX1 F.sup Φ F.zero F.d y t).2⟩
    rw [horb] at hv
    have hv' : S = F.orb y := cldι.injective.image_injective hv
    exact ⟨y, hSK (hv' ▸ F.mem_orb y), ⟨fun h => hv0 (by simp [cldf, h]), T, hT, cldι.injective hTv⟩, hv'⟩
  · left
    by_cases hall : ∀ y ∈ S, X y = 0
    · obtain ⟨z, hz⟩ := hSne
      have hsub : S.Subsingleton := by
        by_contra hn
        exact (hSp.infinite_of_nontrivial (not_subsingleton_iff.1 hn)) (hfin.subset fun y hy => ⟨hSK hy, hall y hy⟩)
      exact ⟨z, hSK hz, hall z hz, hsing z fun w hw => hsub hw hz⟩
    · exfalso
      push Not at hall
      obtain ⟨y, hy, hy0⟩ := hall
      rcases h (cldι y) ⟨y, hy, rfl⟩ with h | ⟨-, -, a, ha, b, hb, ha0, hb0, haω, hbω⟩
      · exact hy0 (by simpa [cldf] using h)
      obtain ⟨a, haS, rfl⟩ := ha
      obtain ⟨b, hbS, rfl⟩ := hb
      have ha0' : X a = 0 := by simpa [cldf] using ha0
      have hb0' : X b = 0 := by simpa [cldf] using hb0
      have hyK := hSK hy
      rw [hom y true] at haω
      rw [hom y false] at hbω
      simp only [if_true, Bool.false_eq_true, if_false] at haω hbω
      have h1 : Tendsto (fun t => Φ t y) atTop (𝓝 a) :=
        hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => hKi t y hyK) fun w _ hw => by
          have : cldι w ∈ ({cldι a} : Set _) := by rw [← haω]; exact ⟨w, hw, rfl⟩
          exact cldι.injective this
      have h2' : Tendsto (fun t => Φ t y) atBot (𝓝 b) :=
        hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => hKi t y hyK) fun w _ hw => by
          have : cldι w ∈ ({cldι b} : Set _) := by rw [← hbω]; exact ⟨w, hw, rfl⟩
          exact cldι.injective this
      have h2 : Tendsto (fun t => Φ (-t) y) atTop (𝓝 b) := h2'.comp tendsto_neg_atTop_atBot
      have hSuniq : ∀ z, Tendsto (fun t => Φ t x) atTop (𝓝 z) → X z = 0 → False := fun z hz hz0 => by
        have : y = z := MapClusterPt.eq_of_tendsto' hy hz
        exact hy0 (this ▸ hz0)
      refine hno y hyK b (hSK hbS) a (hSK haS) hb0' ha0' ?_ ?_ ?_ ?_ ⟨hy0, h2, h1⟩
      · intro hs
        have : y = b := by
          have h3 : Src (fun z => -X z) (fun t => Φ (-t)) b := by
            unfold Src; simpa using hs
          exact F.neg.src_of_cluster h3 h2.mapClusterPt
        exact hy0 (this ▸ hb0')
      · intro hs
        have hxb : x = b := F.src_of_cluster hs hbS
        exact hSuniq b (by rw [hxb]; simp only [F.fix hb0']; exact tendsto_const_nhds) hb0'
      · intro hs
        exact hSuniq a (F.snk_of_cluster hs haS) ha0'
      · intro hs
        have : y = a := F.src_of_cluster hs h1.mapClusterPt
        exact hy0 (this ▸ ha0')

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A zero with a strict Lyapunov function repels. -/
private theorem src_of_lyap {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0) {Q : ℂ → ℝ} (hQ : ContDiff ℝ ∞ Q) {q : ℝ} (hq : 0 < q)
    (hcpt : IsCompact {w | Q w ≤ q}) (hQ0 : Q z = 0)
    (hpos : ∀ w, Q w ≤ q → w ≠ z → 0 < Q w ∧ 0 < fderiv ℝ Q w (X w)) : Src X Φ z := by
  have key : ∀ x, Q x ≤ q → Tendsto (fun t => Φ (-t) x) atTop (𝓝 z) ∧ ∀ t ≥ 0, Q (Φ (-t) x) ≤ Q x := by
    intro x hx
    obtain ⟨σ, h0, h1, h2⟩ := exists_integralCurve_tendsto_atBot_of_sublevel X (F.Xs.of_le (by simp)) Q (hQ.of_le (by simp)) q z hcpt hz
      (fun w hw hne => by rw [hQ0]; exact hpos w hw hne) x hx
    have h3 : ∀ t ≥ 0, σ (-t) = Φ (-t) x := by
      intro t ht
      have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (fun s => σ (-s)) (-X (σ (-s))) s := fun s hs => by
        have := HasDerivAt.scomp (g₁ := σ) (h := fun s : ℝ => -s) s (h2 (-s) (by linarith [hs.1])).2 (hasDerivAt_neg s)
        rw [neg_one_smul] at this; exact this
      have := F.neg.uniqOn (σ := fun s => σ (-s)) ht (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) t ⟨ht, le_refl t⟩
      simpa [h0] using this
    refine ⟨?_, fun t ht => by rw [← h3 t ht]; exact (h2 (-t) (by linarith)).1⟩
    refine (h1.comp tendsto_neg_atTop_atBot).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using h3 t ht
  have hQc := hQ.continuous
  have hsm : ∀ c > 0, ∀ᶠ x in 𝓝 z, Q x < c := fun c hc => hQc.continuousAt.eventually (gt_mem_nhds (by rw [hQ0]; exact hc))
  refine ⟨by simp [hz], fun U hU => ?_, (hsm q hq).mono fun x hx => (key x hx.le).1⟩
  obtain ⟨V, hVU, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hU
  have hK : IsCompact ({w | Q w ≤ q} \ V) := hcpt.diff hVo
  obtain ⟨c, hc, hcq, hcK⟩ : ∃ c > 0, c ≤ q ∧ ∀ w ∈ {w | Q w ≤ q} \ V, c ≤ Q w := by
    rcases ({w | Q w ≤ q} \ V).eq_empty_or_nonempty with he | hne
    · exact ⟨q, hq, le_rfl, by rw [he]; simp⟩
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne hQc.continuousOn
      exact ⟨Q w, (hpos w hw.1 (fun h => hw.2 (h ▸ hzV))).1, hw.1, fun y hy => hmin hy⟩
  filter_upwards [hsm c hc] with x hx t ht
  by_contra hcon
  have h1 := (key x (hx.le.trans hcq)).2 t ht
  have := hcK (Φ (-t) x) ⟨h1.trans (hx.le.trans hcq), fun h => hcon (hVU h)⟩
  linarith

private theorem src_of_det {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : Src X Φ z := by
  obtain ⟨h, Q, q, -, hQ, hq, hc, -, -, -, -, -, hQ0, hpos, -⟩ :=
    exists_exact_change_fderiv_eq_smul_id X F.Xs z hz htr hdet univ univ_mem 1 one_pos
  exact src_of_lyap F hz hQ hq hc hQ0 fun w hw hne => ⟨(hpos w hw hne).1, (hpos w hw hne).2.1⟩

private theorem snk_of_det {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0)
    (htr : LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0) (hdet : 0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ)) : Snk X Φ z := by
  have hd : (fderiv ℝ (fun z => -X z) z : ℂ →ₗ[ℝ] ℂ) = -(fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) := by
    have : fderiv ℝ (fun z => -X z) z = -fderiv ℝ X z := fderiv_fun_neg
    rw [this]; rfl
  have := src_of_det F.neg (z := z) (by simp [hz]) (by rw [hd, map_neg]; linarith) (by
    rw [hd, ← neg_one_smul ℝ, LinearMap.det_smul, Complex.finrank_real_complex]; simpa using hdet)
  unfold Src at this
  simpa using this

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- The divergence of a planar field. -/
private noncomputable def dv (X : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im

private theorem om_dv (A : ℂ →L[ℝ] ℂ) (a b : ℂ) : om (A a) b + om a (A b) = ((A 1).re + (A Complex.I).im) * om a b := by
  have h : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
  rw [h a, h b]
  simp [om]; ring

private theorem dv_cont {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) : Continuous (dv X) := by
  have h := hX.continuous_fderiv (by simp)
  exact (Complex.continuous_re.comp (h.clm_apply continuous_const)).add (Complex.continuous_im.comp (h.clm_apply continuous_const))

private theorem om_hd {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => om (f t) (g t)) (om f' (g t) + om (f t) g') t := by
  have r : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t → HasDerivAt (fun t => (f t).re) f'.re t := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have i : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' t → HasDerivAt (fun t => (f t).im) f'.im t := fun h =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact (((r hf).mul (i hg)).sub ((i hf).mul (r hg))).congr_deriv (by unfold om; ring)

private theorem cldh_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem J_zero (F : CF X Φ) (x : ℂ) : F.J 0 x = 1 := by
  have : Φ 0 = id := funext F.zero
  simp [J, this, om]

private theorem J_d (F : CF X Φ) (t : ℝ) (x : ℂ) : HasDerivAt (fun t => F.J t x) (dv X (Φ t x) * F.J t x) t := by
  have h : ∀ v, HasDerivAt (fun s => fderiv ℝ (Φ s) x v) (fderiv ℝ X (Φ t x) (fderiv ℝ (Φ t) x v)) t := fun v =>
    FlowCalculus.spatial_differential_hasDerivAt (fun _ => X) (F.Xs.comp contDiff_snd) Φ F.s (fun t y => F.d t y) t x v
  have := om_hd (h 1) (h Complex.I)
  rwa [om_dv] at this

private theorem J_add (F : CF X Φ) (s t : ℝ) (x : ℂ) : F.J (s + t) x = F.J s (Φ t x) * F.J t x := by
  have h1 : Φ (s + t) = Φ s ∘ Φ t := funext fun x => (F.add s t x).symm
  have h2 : ∀ v, fderiv ℝ (Φ (s + t)) x v = fderiv ℝ (Φ s) (Φ t x) (fderiv ℝ (Φ t) x v) := fun v => by
    rw [h1, fderiv_comp x ((F.sx s).differentiable (by simp) _) ((F.sx t).differentiable (by simp) _)]; rfl
  rw [J, h2, h2, F.om_D]; rfl

private theorem J_smooth (F : CF X Φ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => F.J p.1 p.2 := by
  have h : ∀ v, ContDiff ℝ ∞ fun p : ℝ × ℂ => fderiv ℝ (Φ p.1) p.2 v := fun v =>
    ContDiff.clm_apply (ContDiff.fderiv (f := fun (p : ℝ × ℂ) (x : ℂ) => Φ p.1 x) (g := fun p => p.2)
      (F.s.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)) contDiff_const
  have r : ∀ {f : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).re := fun h => Complex.reCLM.contDiff.comp h
  have i : ∀ {f : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).im := fun h => Complex.imCLM.contDiff.comp h
  exact ((r (h 1)).mul (i (h _))).sub ((i (h 1)).mul (r (h _)))

/-- Uniform area contraction on a compact forward invariant set. -/
private theorem J_unif (F : CF X Φ) {A : Set ℂ} (hA : IsCompact A) (hAi : ∀ t ≥ 0, ∀ x ∈ A, Φ t x ∈ A) (h : ∀ x ∈ A, ∃ t > 0, F.J t x < 1) :
    ∃ M > 0, ∃ T > 0, ∃ ρ > 0, ρ < 1 ∧ ∀ x ∈ A, ∀ t ≥ 0, F.J t x ≤ M * ρ ^ (t / T - 1) := by
  classical
  choose! τ hτ hJ using h
  have hloc : ∀ x ∈ A, {y | F.J (τ x) y < (F.J (τ x) x + 1) / 2} ∈ 𝓝 x := fun x hx =>
    (F.Jcont.comp (by fun_prop : Continuous fun y : ℂ => (τ x, y))).continuousAt.eventually
      (gt_mem_nhds (by have := hJ x hx; change F.J (τ x) x < _; linarith))
  obtain ⟨S, hSA, hS⟩ := hA.elim_nhds_subcover _ hloc
  -- the finite data
  obtain ⟨T, hT0, hT⟩ : ∃ T > 0, ∀ x ∈ S, τ x ≤ T := by
    obtain ⟨T, hT⟩ := (S.finite_toSet.image τ).bddAbove
    exact ⟨max T 1, by positivity, fun x hx => (hT ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ x ∈ S, m ≤ τ x := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, hx, h⟩ := S.exists_min_image τ hne
      exact ⟨τ x, hτ x (hSA x hx), h⟩
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ > 0, ρ < 1 ∧ ∀ x ∈ S, (F.J (τ x) x + 1) / 2 ≤ ρ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    · obtain ⟨x, hx, h⟩ := S.exists_max_image (fun x => (F.J (τ x) x + 1) / 2) hne
      exact ⟨_, by have := F.J_pos (τ x) x; linarith, by have := hJ x (hSA x hx); linarith, h⟩
  have key : ∀ x ∈ A, ∃ t, m ≤ t ∧ t ≤ T ∧ F.J t x ≤ ρ := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hS hx)
    exact ⟨τ y, hm y hy, hT y hy, (le_of_lt hxy).trans (hρ y hy)⟩
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hA).exists_bound_of_continuousOn F.Jcont.continuousOn
  have hM' : ∀ x ∈ A, ∀ t, 0 ≤ t → t ≤ T → F.J t x ≤ max M 1 := fun x hx t h0 h1 =>
    ((le_abs_self _).trans (hM (t, x) ⟨⟨h0, h1⟩, hx⟩)).trans (le_max_left _ _)
  refine ⟨max M 1, by positivity, T, hT0, ρ, hρ0, hρ1, ?_⟩
  have main : ∀ n : ℕ, ∀ x ∈ A, ∀ t, 0 ≤ t → t ≤ n * m → F.J t x ≤ max M 1 * ρ ^ (t / T - 1) := by
    intro n
    have small : ∀ x ∈ A, ∀ t, 0 ≤ t → t ≤ T → F.J t x ≤ max M 1 * ρ ^ (t / T - 1) := fun x hx t h0 h1 => by
      refine (hM' x hx t h0 h1).trans (le_mul_of_one_le_right (by positivity) ?_)
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1.le ?_
      rw [sub_nonpos, div_le_one hT0]; exact h1
    induction n with
    | zero =>
      intro x hx t h0 h1
      exact small x hx t h0 (by simp at h1; linarith)
    | succ n ih =>
      intro x hx t h0 h1
      rcases le_total t T with h2 | h2
      · exact small x hx t h0 h2
      obtain ⟨s, hs1, hs2, hs3⟩ := key x hx
      have h3 := ih (Φ s x) (hAi s (by linarith) x hx) (t - s) (by linarith) (by push_cast at h1; linarith)
      have h4 : F.J t x = F.J (t - s) (Φ s x) * F.J s x := by rw [← F.J_add, sub_add_cancel]
      rw [h4]
      calc _ ≤ (max M 1 * ρ ^ ((t - s) / T - 1)) * ρ := mul_le_mul h3 hs3 (F.J_pos _ _).le (by positivity)
        _ = max M 1 * ρ ^ ((t - s) / T - 1 + 1) := by rw [mul_assoc, Real.rpow_add_one hρ0.ne']
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_) (by positivity)
          have : s / T ≤ 1 := (div_le_one hT0).2 hs2
          rw [sub_div]; linarith
  intro x hx t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t / m)
  exact main n x hx t ht ((div_le_iff₀ hm0).1 hn)

private theorem dv_smul {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hX : ContDiff ℝ ∞ X) (z : ℂ) :
    dv (fun z => W z • X z) z = fderiv ℝ W z (X z) + W z * dv X z := by
  have h1 := ((hW.differentiable (by simp) z).hasFDerivAt.smul (hX.differentiable (by simp) z).hasFDerivAt).fderiv
  have h2 : fderiv ℝ W z (X z) = (X z).re * fderiv ℝ W z 1 + (X z).im * fderiv ℝ W z Complex.I := by
    conv_lhs => rw [show X z = (X z).re • (1 : ℂ) + (X z).im • Complex.I by apply Complex.ext <;> simp, map_add, map_smul, map_smul]
    rfl
  unfold dv
  have h3 : fderiv ℝ (fun z => W z • X z) z = _ := h1
  rw [h3, h2]
  simp; ring

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- The set `C` attracts the points of `Ω` near it, and no other orbit in `Ω` comes from `C`. -/
private structure Att (_ : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (C Ω : Set ℂ) : Prop where
  attr : ∃ V, IsOpen V ∧ C ⊆ V ∧ ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop (𝓝ˢ C)
  rep : ∀ x ∈ Ω, ∀ y ∈ C, ¬ MapClusterPt y atTop fun t => Φ (-t) x
  stab : ∀ U ∈ 𝓝ˢ C, ∀ y ∈ C, ∀ᶠ x in 𝓝 y, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem tendsto_shift (F : CF X Φ) {l : Filter ℂ} {x : ℂ} (h : Tendsto (fun t => Φ t x) atTop l) (s : ℝ) :
    Tendsto (fun t => Φ t (Φ s x)) atTop l := by
  refine (h.comp (tendsto_atTop_add_const_right _ s tendsto_id)).congr fun t => ?_
  simp [F.add]

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- An isolated zero all of whose nearby orbits leave a neighbourhood. -/
private def Iso (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (z : ℂ) : Prop := ∃ R > 0, ∀ x ≠ z, ∃ t, Φ t x ∉ closedBall z R

/-- The standing assumptions on the zeros in a set: finitely many, each attracting, repelling or a saddle, and no orbit joins two saddles. -/
private structure Good (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (K : Set ℂ) : Prop where
  fin : {z | z ∈ K ∧ X z = 0}.Finite
  iso : ∀ z ∈ K, X z = 0 → Iso X Φ z
  no : ∀ y ∈ K, ∀ a ∈ K, ∀ b ∈ K, X a = 0 → X b = 0 →
      ¬ Snk X Φ a → ¬ Src X Φ a → ¬ Snk X Φ b → ¬ Src X Φ b → ¬ Conn X Φ y a b

private theorem Good.mono {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {K L : Set ℂ} (h : Good X Φ K) (hL : L ⊆ K) : Good X Φ L where
  fin := h.fin.subset fun _ hz => ⟨hL hz.1, hz.2⟩
  iso z hz := h.iso z (hL hz)
  no y hy a ha b hb := h.no y (hL hy) a (hL ha) b (hL hb)

private theorem Src.neg {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {z : ℂ} : Src (fun z => -X z) (fun t => Φ (-t)) z ↔ Snk X Φ z := by
  unfold Src; simp

private theorem Good.neg {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {K : Set ℂ} (h : Good X Φ K) : Good (fun z => -X z) (fun t => Φ (-t)) K where
  fin := by simpa using h.fin
  iso z hz hz0 := by
    obtain ⟨R, hR, h1⟩ := h.iso z hz (by simpa using hz0)
    exact ⟨R, hR, fun x hx => by obtain ⟨t, ht⟩ := h1 x hx; exact ⟨-t, by simpa using ht⟩⟩
  no y hy a ha b hb ha0 hb0 h1 h2 h3 h4 h5 := by
    refine h.no y hy b hb a ha (by simpa using hb0) (by simpa using ha0) (fun h => h4 (Src.neg.2 h)) h3 (fun h => h2 (Src.neg.2 h)) h1
      ⟨by simpa using h5.1, h5.2.2, by simpa using h5.2.1⟩

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem src_iso (F : CF X Φ) {z : ℂ} (h : Src X Φ z) : Iso X Φ z := by
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h.attr
  refine ⟨R, hR, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  -- the forward cluster points lie in the ball, so their backward orbits tend to `z`
  obtain ⟨y, hyB, hy⟩ := (isCompact_closedBall z R).exists_mapClusterPt (f := atTop) (u := fun t => Φ t x)
    (by rw [le_principal_iff, mem_map]; exact univ_mem' hcon)
  -- a point of the orbit near `y` stays close to its backward orbit; use stability at `z`
  have hU : ({x} : Set ℂ)ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds (fun h => hx (by simpa using h.symm))
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 (h.stab _ hU)
  obtain ⟨s, hs, hs0⟩ := (((hb hyB).eventually (hVo.mem_nhds hzV)).and (eventually_ge_atTop 0)).exists
  have h1 : ∀ᶠ w in 𝓝 y, Φ (-s) w ∈ V := (F.cx (-s)).continuousAt.eventually (hVo.mem_nhds hs)
  obtain ⟨t, ht, ht0⟩ := ((hy.frequently h1).and_eventually (eventually_ge_atTop s)).exists
  have h2 := hV ht (t - s) (by linarith)
  apply h2
  simp only [F.add]
  rw [show -(t - s) + (-s + t) = 0 by ring, F.zero]; rfl

private theorem snk_iso (F : CF X Φ) {z : ℂ} (h : Snk X Φ z) : Iso X Φ z := by
  obtain ⟨R, hR, h1⟩ := F.neg.src_iso (Src.neg.2 h)
  exact ⟨R, hR, fun x hx => by obtain ⟨t, ht⟩ := h1 x hx; exact ⟨-t, ht⟩⟩

private theorem sad_iso (F : CF X Φ) {z : ℂ} (hz : X z = 0) (hdet : LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0) : Iso X Φ z := by
  obtain ⟨R, hR, -, κ, hκ, C, W, -, -, -, -, -, -, H⟩ := exists_local_separatrices X F.Xs F.sup z hz hdet 1 one_pos
  obtain ⟨-, h2⟩ := H X (F.Xs.differentiable (by simp)) F.lip hz (fun _ _ => rfl) (fun _ _ => by simpa using hκ.le)
  exact ⟨R, hR, fun x hx => (h2 (fun t => Φ t x) (fun t => F.d t x) (by simpa [F.zero] using hx)).2.2⟩

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- the divergence-free field of a function -/
private noncomputable def ham (h : ℂ → ℝ) (z : ℂ) : ℂ := ⟨dt h z, -ds h z⟩

private theorem ham_smul (s : ℝ) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (z : ℂ) : ham (fun p => s * h p) z = s • ham h z := by
  have h1 : fderiv ℝ (fun p => s * h p) z = s • fderiv ℝ h z :=
    ((hh.differentiable (by simp) z).hasFDerivAt.const_mul s).fderiv
  apply Complex.ext <;> simp [ham, dt, ds, h1]

private theorem ts_mul (s : ℝ) (h : ℂ → ℝ) : tsupport (fun p => s * h p) ⊆ tsupport h := closure_mono fun p hp h0 => hp (by simp [h0])

private theorem ham_off {h : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport h) : ham h z = 0 := by
  have h2 : fderiv ℝ h z = 0 := image_eq_zero_of_notMem_tsupport fun h3 => hz (tsupport_fderiv_subset ℝ h3)
  apply Complex.ext <;> simp [ham, dt, ds, h2]

private theorem ham_smooth {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (ham h) := by
  have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ h z Complex.I := (hh.fderiv_right (by simp)).clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ fun z => fderiv ℝ h z 1 := (hh.fderiv_right (by simp)).clm_apply contDiff_const
  have : ham h = fun z => (fderiv ℝ h z Complex.I) • (1 : ℂ) + (-(fderiv ℝ h z 1)) • Complex.I := by
    funext z; apply Complex.ext <;> simp [ham, dt, ds]
  rw [this]
  exact (h1.smul contDiff_const).add (h2.neg.smul contDiff_const)

/-- The disks reached during the construction. -/
private structure Sta (H : V 1 → ℝ) (e : ℂ → V 1) (ρ r : ℝ) (O : Set (V 1)) (s : ℝ) (e₁ : ℂ → V 1) : Prop where
  im : IsImmersedDisk H e₁ s
  rs : r < s
  mo : MapsTo e₁ (closedBall 0 r) O
  inj : InjOn e (ball 0 ρ) → InjOn e₁ (ball 0 s)

/-- the characteristic field with a sign -/
private noncomputable def sg (s : ℝ) (e : ℂ → V 1) (z : ℂ) : ℂ := s • charField e z

private theorem sg_smooth (s : ℝ) {e : ℂ → V 1} (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (sg s e) :=
  (contDiff_const (c := s)).smul (contDiff_charField e he)

private theorem dv_const_smul (s : ℝ) {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (z : ℂ) : dv (fun z => s • X z) z = s * dv X z := by
  have a1 : fderiv ℝ (fun p => s • X p) z = s • fderiv ℝ X z := ((hX.differentiable (by simp) z).hasFDerivAt.const_smul s).fderiv
  unfold dv; rw [a1]; simp; ring

namespace Sta

variable {H : V 1 → ℝ} {e : ℂ → V 1} {ρ r : ℝ} {O : Set (V 1)} {t : ℝ} {e₁ : ℂ → V 1}

private theorem mid (h : Sta H e ρ r O t e₁) : ∃ t', r < t' ∧ t' < t := ⟨(r + t) / 2, by linarith [h.rs], by linarith [h.rs]⟩

private theorem opR (hH : IsStrictlyStarShapedLevel H) (hr : 1 < r) (hO : IsOpen O) (h : Sta H e ρ r O t e₁) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, dv (fun z => W z • sg s e₁ z) z ≠ 0) :
    ∃ ε > 0, ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ K → (∀ z, |g z| < ε) → ∃ (t' : ℝ) (e₂ : ℂ → V 1) (k : ℂ → ℝ),
      Sta H e ρ r O t' e₂ ∧ (∀ z ∉ K, e₂ =ᶠ[𝓝 z] e₁) ∧ ∀ z ∈ ball (0 : ℂ) t', 0 < k z ∧ sg s e₂ z = k z • (W z • sg s e₁ z + ham g z) := by
  obtain ⟨t', h1, h2⟩ := h.mid
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hss
  have hWs : ContDiff ℝ ∞ fun z => W z • charField e₁ z := hW.smul (contDiff_charField e₁ h.im.1)
  have hdiv' : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e₁ w) z 1).re + (fderiv ℝ (fun w => W w • charField e₁ w) z Complex.I).im ≠ 0 := fun z hz h0 => by
    apply hdiv z hz
    have : (fun z => W z • sg s e₁ z) = fun z => s • (W z • charField e₁ z) := funext fun z => by simp only [sg]; rw [smul_comm]
    rw [this, dv_const_smul s hWs]
    unfold dv; rw [h0, mul_zero]
  obtain ⟨ε, hε, H1⟩ := exists_immersedDisk_smul_charField_add H hH e₁ t t' h.im (hr.trans h1) h2 W hW hW0 K hK (hKr.trans (ball_subset_ball h1.le)) hdiv' O hO
    (fun z hz => h.mo (ball_subset_closedBall (hKr hz)))
  refine ⟨ε, hε, fun g hg hgK hgε => ?_⟩
  obtain ⟨e₂, k, k1, k2, k3, k4, k5⟩ := H1 (fun z => s * g z) (contDiff_const.mul hg)
    ((ts_mul s g).trans hgK) (fun z => by rw [abs_mul, hsa, one_mul]; exact hgε z)
  refine ⟨t', e₂, k, ⟨k1, h1, fun z hz => ?_, fun hi => k2 (h.inj hi)⟩, k4, fun z hz => ⟨(k5 z hz).1, ?_⟩⟩
  · by_cases hzK : z ∈ K
    · exact k3 hzK
    · rw [(k4 z hzK).eq_of_nhds]; exact h.mo hz
  · have h3 := (k5 z hz).2
    have h4 : (⟨dt (fun z => s * g z) z, -ds (fun z => s * g z) z⟩ : ℂ) = s • ham g z := ham_smul s hg z
    simp only [sg]
    rw [h3, h4, smul_comm s (k z), smul_add, smul_smul s s, hss, one_smul, smul_comm s (W z)]

private theorem opS (hH : IsStrictlyStarShapedLevel H) (hr : 1 < r) (hO : IsOpen O) (h : Sta H e ρ r O t e₁) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → ℂ → ℝ}
    (hg : ContDiff ℝ ∞ fun q : P × ℂ => g q.1 q.2) (hg0 : ∀ z, g 0 z = 0) {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ ball 0 r)
    (hgK : ∀ p, tsupport (g p) ⊆ K) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ (t' : ℝ) (e₂ : ℂ → V 1), Sta H e ρ r O t' e₂ ∧ (∀ z ∉ K, e₂ =ᶠ[𝓝 z] e₁) ∧ ∀ z, sg s e₂ z = sg s e₁ z + ham (g p) z := by
  obtain ⟨t', h1, h2⟩ := h.mid
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, Metric.thickening δ (e₁ '' closedBall 0 r) ⊆ O :=
    ((isCompact_closedBall 0 r).image h.im.1.continuous).exists_thickening_subset_open hO (mapsTo_iff_image_subset.1 h.mo)
  have hgp : ∀ p, ContDiff ℝ ∞ (g p) := fun p => hg.comp (contDiff_const.prodMk contDiff_id)
  filter_upwards [eventually_exists_immersedDisk_charField_add H hH e₁ t h.im t' (hr.trans h1) h2 (fun p z => s * g p z) (contDiff_const.mul hg)
    (fun z => by rw [hg0, mul_zero]) K hK (hKr.trans (ball_subset_ball h1.le)) (fun p => (ts_mul s (g p)).trans (hgK p)) 0 (δ / 2) (half_pos hδ)] with p hp
  obtain ⟨e₂, k1, k2, k3, k4, k5⟩ := hp
  refine ⟨t', e₂, ⟨k1, h1, fun z hz => hδO (mem_thickening_iff.2 ⟨e₁ z, ⟨z, hz, rfl⟩, ?_⟩), fun hi => k2 (h.inj hi)⟩, k3, fun z => ?_⟩
  · have := k4 0 le_rfl z
    rw [norm_iteratedFDeriv_zero] at this
    rw [dist_eq_norm]; linarith
  · have h4 : (⟨dt (fun z => s * g p z) z, -ds (fun z => s * g p z) z⟩ : ℂ) = s • ham (g p) z := ham_smul s (hgp p) z
    simp only [sg]
    rw [k5, h4, smul_add, smul_smul, hss, one_smul]

/-- At a zero in the disk the divergence does not vanish. -/
private theorem dv_ne (hH : IsStrictlyStarShapedLevel H) (h : Sta H e ρ r O t e₁) {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) t)
    (h0 : sg s e₁ z = 0) : dv (sg s e₁) z ≠ 0 := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : charField e₁ z = 0 := (smul_eq_zero.1 h0).resolve_left hs0
  have h2 : dv (sg s e₁) z = s * dv (charField e₁) z := dv_const_smul s (contDiff_charField e₁ h.im.1) z
  rw [h2]
  refine mul_ne_zero hs0 ?_
  unfold dv
  rw [charField_div_eq_omega0 e₁ h.im.1]
  exact omega0_ds_dt_ne_zero_of_charField_eq_zero_of_isImmersedDisk H hH e₁ t h.im z hz h1

end Sta

/-- Two proportional fields have proportional linearizations at a common zero. -/
private theorem deriv_prop {Y Z : ℂ → ℂ} {k : ℂ → ℝ} {z : ℂ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (h : ∀ᶠ w in 𝓝 z, 0 < k w ∧ Y w = k w • Z w)
    (hZ0 : Z z = 0) (hd : LinearMap.det (fderiv ℝ Z z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (hdv : dv Y z ≠ 0) : ∃ c : ℝ, 0 < c ∧ fderiv ℝ Y z = c • fderiv ℝ Z z := by
  have hY0 : Y z = 0 := by rw [h.self_of_nhds.2, hZ0, smul_zero]
  set A := fderiv ℝ Y z with hA
  set B := fderiv ℝ Z z with hB
  have key : ∀ v : ℂ, om (A v) (B v) = 0 ∧ 0 ≤ (A v).re * (B v).re + (A v).im * (B v).im := fun v => by
    have hl : ∀ {X : ℂ → ℂ}, ContDiff ℝ ∞ X → X z = 0 → Tendsto (fun s : ℝ => s⁻¹ • X (z + s • v)) (𝓝[≠] 0) (𝓝 (fderiv ℝ X z v)) := fun {X} hX hX0 => by
      have h1 : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have h2 : HasFDerivAt X (fderiv ℝ X z) (z + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact (hX.differentiable (by simp) z).hasFDerivAt
      have h3 := hasDerivAt_iff_tendsto_slope_zero.1 (h2.comp_hasDerivAt (0 : ℝ) h1)
      simpa [hX0] using h3
    have hYl := hl hY hY0
    have hZl := hl hZ hZ0
    have hc : Tendsto (fun s : ℝ => z + s • v) (𝓝[≠] 0) (𝓝 z) := by
      have : Continuous fun s : ℝ => z + s • v := by fun_prop
      have h1 := this.tendsto 0; rw [zero_smul, add_zero] at h1; exact h1.mono_left nhdsWithin_le_nhds
    have he := hc.eventually h
    have r : ∀ {f : ℝ → ℂ} {a : ℂ}, Tendsto f (𝓝[≠] 0) (𝓝 a) → Tendsto (fun s => (f s).re) (𝓝[≠] 0) (𝓝 a.re) := fun h => (Complex.continuous_re.tendsto _).comp h
    have i : ∀ {f : ℝ → ℂ} {a : ℂ}, Tendsto f (𝓝[≠] 0) (𝓝 a) → Tendsto (fun s => (f s).im) (𝓝[≠] 0) (𝓝 a.im) := fun h => (Complex.continuous_im.tendsto _).comp h
    constructor
    · refine tendsto_nhds_unique (((r hYl).mul (i hZl)).sub ((i hYl).mul (r hZl))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [he] with s hs
      rw [hs.2]; simp; ring
    · refine ge_of_tendsto (((r hYl).mul (r hZl)).add ((i hYl).mul (i hZl))) ?_
      filter_upwards [he] with s hs
      rw [hs.2]
      have : 0 ≤ k (z + s • v) * ((s⁻¹ * (Z (z + s • v)).re) ^ 2 + (s⁻¹ * (Z (z + s • v)).im) ^ 2) := mul_nonneg hs.1.le (by positivity)
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
      nlinarith
  have hBi : Function.Injective B := by
    have := LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)))
    exact this
  have hB0 : om (B 1) (B Complex.I) ≠ 0 := om_ne_zero hBi
  have hcol : ∀ v : ℂ, v ≠ 0 → ∃ c : ℝ, 0 ≤ c ∧ A v = c • B v := fun v hv => by
    have hBv : B v ≠ 0 := fun h0 => hv (hBi (h0.trans (map_zero _).symm))
    have hn := Complex.normSq_pos.2 hBv
    obtain ⟨h1, h2⟩ := key v
    refine ⟨(Complex.normSq (B v))⁻¹ * ((A v).re * (B v).re + (A v).im * (B v).im), by positivity, ?_⟩
    rw [mul_smul, eq_inv_smul_iff₀ hn.ne']
    rw [Complex.normSq_apply]
    unfold om at h1
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]; linear_combination (-(B v).im) * h1 * (-1)
    · simp only [Complex.smul_im, smul_eq_mul]; linear_combination (-(B v).re) * h1
  obtain ⟨c₁, hc₁, e1⟩ := hcol 1 one_ne_zero
  obtain ⟨c₂, hc₂, e2⟩ := hcol Complex.I Complex.I_ne_zero
  obtain ⟨c₃, -, e3⟩ := hcol (1 + Complex.I) (fun h => by have := congrArg Complex.re h; simp at this)
  rw [map_add, map_add, e1, e2, smul_add] at e3
  have g1 : c₁ = c₃ := by
    have := congrArg (fun w => om w (B Complex.I)) e3
    simp only [om, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at this
    refine mul_right_cancel₀ hB0 ?_
    unfold om; linear_combination this
  have g2 : c₂ = c₃ := by
    have := congrArg (fun w => om (B 1) w) e3
    simp only [om, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at this
    refine mul_right_cancel₀ hB0 ?_
    unfold om; linear_combination this
  have hAB : A = c₁ • B := by
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [hv]
    simp only [map_add, map_smul, e1, e2, g1, g2, ContinuousLinearMap.smul_apply, smul_add]
  refine ⟨c₁, hc₁.lt_of_ne fun h0 => hdv ?_, hAB⟩
  unfold dv; rw [← hA, hAB, ← h0]; simp

/-- A closed curve that follows the field. -/
private structure Lf (X : ℂ → ℂ) (c : ℝ → ℂ) : Prop where
  s : ContDiff ℝ ∞ c
  per : ∀ t, c (t + 1) = c t
  ne : ∀ t, deriv c t ≠ 0
  fw : ∀ t, ∃ μ : ℝ, 0 < μ ∧ X (c t) = μ • deriv c t

private theorem Lf.mono {X Y : ℂ → ℂ} {c : ℝ → ℂ} (h : Lf X c) (hXY : ∀ t, ∃ k : ℝ, 0 < k ∧ Y (c t) = k • X (c t)) : Lf Y c :=
  ⟨h.s, h.per, h.ne, fun t => by
    obtain ⟨μ, h1, h2⟩ := h.fw t
    obtain ⟨k, h3, h4⟩ := hXY t
    exact ⟨k * μ, mul_pos h3 h1, by rw [h4, h2, smul_smul]⟩⟩

private theorem Lf.neg {X : ℂ → ℂ} {c : ℝ → ℂ} (h : Lf X c) : Lf (fun z => -X z) fun t => c (-t) := by
  have hd : ∀ t, deriv (fun t => c (-t)) t = -deriv c (-t) := fun t => deriv_comp_neg c t
  refine ⟨h.s.comp contDiff_neg, fun t => ?_, fun t => by rw [hd]; exact neg_ne_zero.2 (h.ne _), fun t => ?_⟩
  · have := h.per (-(t + 1)); rw [show -(t + 1) + 1 = -t by ring] at this; exact this.symm
  · obtain ⟨μ, h1, h2⟩ := h.fw (-t)
    exact ⟨μ, h1, by rw [hd, h2, smul_neg]⟩

private theorem range_neg {c : ℝ → ℂ} : range (fun t => c (-t)) = range c := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨-t, by simp⟩

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem loop_orb (F : CF X Φ) {c : ℝ → ℂ} (h : Lf X c) : CPer X Φ (c 0) ∧ F.orb (c 0) = range c := by
  choose μ hμ hμc using h.fw
  have hc1 : Continuous (deriv c) := h.s.continuous_deriv (by simp)
  have hcd : ∀ t, HasDerivAt c (deriv c t) t := fun t => (h.s.differentiable (by simp) t).hasDerivAt
  -- `1/μ` is continuous
  have hinv : ∀ t, (μ t)⁻¹ = ‖deriv c t‖ / ‖X (c t)‖ := fun t => by
    rw [hμc, norm_smul, Real.norm_eq_abs, abs_of_pos (hμ t)]
    have := norm_ne_zero_iff.2 (h.ne t); have := (hμ t).ne'
    field_simp
  have hX0 : ∀ t, X (c t) ≠ 0 := fun t h0 => by
    rw [hμc, smul_eq_zero] at h0; exact h0.elim (hμ t).ne' (h.ne t)
  have hic : Continuous fun t => (μ t)⁻¹ := by
    simp only [hinv]
    exact hc1.norm.div (F.Xs.continuous.comp h.s.continuous).norm fun t => norm_ne_zero_iff.2 (hX0 t)
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (μ s)⁻¹ with hG
  have hGd : ∀ t, HasDerivAt G ((μ t)⁻¹) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hic.intervalIntegrable _ _) (hic.stronglyMeasurableAtFilter _ _) hic.continuousAt
  have hG0 : G 0 = 0 := by simp [hG]
  have key : ∀ t, Φ (G t) (c 0) = c t := by
    have h1 : ∀ t, HasDerivAt (fun t => Φ (-(G t)) (c t)) 0 t := fun t => by
      have hf := (F.s.differentiable (by simp) (-(G t), c t)).hasFDerivAt
      have h2 := hf.comp_hasDerivAt t ((hGd t).neg.prodMk (hcd t))
      refine h2.congr_deriv ?_
      have e1 : fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-(G t), c t) (1, 0) = X (Φ (-(G t)) (c t)) :=
        (hf.comp_hasDerivAt (-(G t)) (f := fun s : ℝ => ((s, c t) : ℝ × ℂ)) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).unique (F.d _ _)
      have e2 : fderiv ℝ (fun p : ℝ × ℂ => Φ p.1 p.2) (-(G t), c t) (0, X (c t)) = X (Φ (-(G t)) (c t)) := by
        rw [← F.push]
        have a1 : HasFDerivAt (fun z : ℂ => ((-(G t), z) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) (c t) := hasFDerivAt_prodMk_right _ _
        have a2 := (hf.comp (c t) a1).fderiv
        have a3 : fderiv ℝ (Φ (-(G t))) (c t) = _ := a2
        rw [a3]; rfl
      have e3 : deriv c t = (μ t)⁻¹ • X (c t) := by rw [hμc, smul_smul, inv_mul_cancel₀ (hμ t).ne', one_smul]
      have e4 : ((-(μ t)⁻¹, deriv c t) : ℝ × ℂ) = (-(μ t)⁻¹) • ((1 : ℝ), (0 : ℂ)) + (μ t)⁻¹ • ((0 : ℝ), X (c t)) := by
        rw [e3]; ext <;> simp
      rw [e4, map_add, map_smul, map_smul, e1, e2, neg_smul, neg_add_cancel]
    intro t
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
    simp only [hG0, neg_zero, F.zero] at h2
    rw [← h2, F.forth]
  have hG1 : 0 < G 1 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos (hic.intervalIntegrable _ _) (fun t => inv_pos.2 (hμ t)) one_pos
  have hG1p : Φ (G 1) (c 0) = c 0 := by rw [key]; have := h.per 0; rwa [zero_add] at this
  refine ⟨⟨hX0 0, G 1, hG1, hG1p⟩, Subset.antisymm ?_ ?_⟩
  · have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hGd t).continuousAt
    rintro _ ⟨s, rfl⟩
    -- reduce the time to one period
    obtain ⟨n, hn⟩ : ∃ n : ℤ, s - n * G 1 ∈ Icc 0 (G 1) := ⟨⌊s / G 1⌋, by
      have h1 := Int.floor_le (s / G 1); have h2 := Int.lt_floor_add_one (s / G 1)
      rw [le_div_iff₀ hG1] at h1; rw [div_lt_iff₀ hG1] at h2
      constructor <;> nlinarith⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hGc.continuousOn (show s - n * G 1 ∈ Icc (G 0) (G 1) by rw [hG0]; exact hn)
    refine ⟨t, ?_⟩
    rw [← key, ht]
    have := F.per_int hG1p n (s - n * G 1)
    rw [← this]; change _ = Φ s (c 0); congr 1; ring
  · rintro _ ⟨t, rfl⟩; exact ⟨G t, key t⟩

private theorem orb_loop (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) : ∃ c, Lf X c ∧ range c = F.orb p := by
  obtain ⟨h0, T, hT, hTp⟩ := hp
  have hd : ∀ t, HasDerivAt (fun t : ℝ => Φ (T * t) p) (T • X (Φ (T * t) p)) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => T * t) T t := by simpa using (hasDerivAt_id t).const_mul T
    exact HasDerivAt.scomp t (F.d (T * t) p) a
  refine ⟨fun t => Φ (T * t) p, ⟨?_, fun t => ?_, fun t => ?_, fun t => ⟨T⁻¹, inv_pos.2 hT, ?_⟩⟩, ?_⟩
  · exact F.s.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
  · rw [show T * (t + 1) = T * t + T by ring, F.per_add hTp]
  · rw [(hd t).deriv]; exact smul_ne_zero hT.ne' (F.ne_zero h0 _)
  · rw [(hd t).deriv, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
  · ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨T * t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t / T, by simp only; rw [mul_div_cancel₀ _ hT.ne']⟩

end CF

/-- A compactly supported field with its flow that agrees with a given field near a closed ball. -/
private theorem cut_ex {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (r : ℝ) (hr : 0 < r) : ∃ (Y : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ), CF Y Φ ∧ ∀ z ∈ ball (0 : ℂ) r, Y =ᶠ[𝓝 z] X := by
  let θ : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr, by linarith⟩
  obtain ⟨Φ, hΦ⟩ := CF.exists (θ.contDiff.smul hX) θ.hasCompactSupport.smul_right
  refine ⟨_, Φ, hΦ, fun z hz => ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have : θ w = 1 := θ.one_of_mem_closedBall (ball_subset_closedBall hw)
  change θ w • X w = X w
  rw [this, one_smul]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Manifold

/-- A smooth cutoff function: `1` near the compact set `K`, compact support in the open set `U`. -/
private theorem cld_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K U : Set E) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨L', hL', hKL', hLU'⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, hr, hs, h1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ E) (isOpen_interior (s := L)) hL'.isClosed hLU'
  have hsL : tsupport χ ⊆ L := by
    rw [tsupport, hs]; exact closure_minimal interior_subset hL.isClosed
  refine ⟨χ, hχ.contDiff, HasCompactSupport.of_support_subset_isCompact hL (subset_closure.trans hsL),
    hsL.trans hLU, fun x => hr ⟨x, rfl⟩, ?_⟩
  exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hKL') fun x hx => (h1 x).1 (interior_subset hx)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- The exterior derivative of a one-form. -/
private noncomputable def cldD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : E → E →L[ℝ] ℝ) (p u w : E) : ℝ :=
  fderiv ℝ α p u w - fderiv ℝ α p w u

private noncomputable def cldA : ℂ × ℝ := ((1 : ℂ), 0)
private noncomputable def cldB : ℂ × ℝ := (Complex.I, 0)
private noncomputable def cldC : ℂ × ℝ := (0, 1)

private theorem cld_dec (w : ℂ × ℝ) : w = w.1.re • cldA + w.1.im • cldB + w.2 • cldC := by
  ext <;> simp [cldA, cldB, cldC]

private noncomputable def cldY (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  cldD α p cldB cldC • cldA + cldD α p cldC cldA • cldB + cldD α p cldA cldB • cldC

private theorem cldY_ker (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p w : ℂ × ℝ) : cldD α p (cldY α p) w = 0 := by
  rw [cld_dec w]
  simp only [cldY, cldD, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem cldY_snd (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (p : ℂ × ℝ) : (cldY α p).2 = cldD α p cldA cldB := by
  simp [cldY, cldA, cldB, cldC]

/-- Pushing the plane `s = 0` along the Reeb field of a contact form on `ℂ × ℝ`. -/
private theorem cld_push (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U) (hα : ContDiffOn ℝ ∞ α U)
    (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, cldD α (z, 0) cldA cldB ≠ 0)
    (hcont : ∀ z ∈ K, α (z, 0) (cldY α (z, 0)) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v := by
  -- the Reeb field
  have hDα : ContDiffOn ℝ ∞ (fun p => fderiv ℝ α p) U := hα.fderiv_of_isOpen hU (by simp)
  have hd : ∀ u w, ContDiffOn ℝ ∞ (fun p => cldD α p u w) U := fun u w =>
    ((hDα.clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
      ((hDα.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hY : ContDiffOn ℝ ∞ (cldY α) U :=
    (((hd _ _).smul contDiffOn_const).add ((hd _ _).smul contDiffOn_const)).add ((hd _ _).smul contDiffOn_const)
  have hαY : ContDiffOn ℝ ∞ (fun p => α p (cldY α p)) U := hα.clm_apply hY
  set U₁ : Set (ℂ × ℝ) := U ∩ {p | α p (cldY α p) ≠ 0} with hU₁
  have hU₁o : IsOpen U₁ := hαY.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  set K₀ : Set (ℂ × ℝ) := (fun z : ℂ => (z, (0 : ℝ))) '' K with hK₀
  have hK₀c : IsCompact K₀ := hK.image (by fun_prop)
  have hK₀U : K₀ ⊆ U₁ := by rintro _ ⟨z, hz, rfl⟩; exact ⟨hKU z hz, hcont z hz⟩
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1⟩ := cld_cutoff K₀ U₁ hK₀c hU₁o hK₀U
  set X : ℂ × ℝ → ℂ × ℝ := fun p => (χ p * (α p (cldY α p))⁻¹) • cldY α p with hX
  have hXs : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U₁
    · have hn := hU.mem_nhds hp.1
      exact ((hχ.contDiffAt).mul ((hαY.contDiffAt hn).inv hp.2)).smul (hY.contDiffAt hn)
    · have : X =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hp (hχU h)] with q hq
        simp [hX, image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq this
  obtain ⟨Φ, hΦ, hΦ0, hΦa, hΦd, hΦi, -⟩ := FlowCalculus.exists_smooth_flow_of_compact_support X hXs
    ⟨tsupport χ, hχc, fun y hy => by simp [hX, image_eq_zero_of_notMem_tsupport hy]⟩
  -- the good neighbourhood
  obtain ⟨N, hNo, hKN, hN⟩ : ∃ N : Set (ℂ × ℝ), IsOpen N ∧ K₀ ⊆ N ∧ ∀ p ∈ N, p ∈ U₁ ∧ χ p = 1 ∧ (X p).2 ≠ 0 := by
    have h1 : ∀ᶠ p in 𝓝ˢ K₀, p ∈ U₁ ∧ χ p = 1 ∧ (X p).2 ≠ 0 := by
      refine (Filter.eventually_of_mem (hU₁o.mem_nhdsSet.2 hK₀U) fun _ h => h).and (hχ1.and ?_)
      rw [eventually_nhdsSet_iff_forall]
      rintro _ ⟨z, hz, rfl⟩
      refine (continuous_snd.comp hXs.continuous).continuousAt.eventually_ne ?_
      have : χ (z, 0) = 1 := hχ1.self_of_nhdsSet _ ⟨z, hz, rfl⟩
      simp only [hX, Function.comp, Prod.smul_snd, this, one_mul, cldY_snd, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (hcont z hz)) (hdens z hz)
    obtain ⟨N, hN, h2, h3⟩ := eventually_nhdsSet_iff_exists.1 h1
    exact ⟨N, hN, h2, h3⟩
  have hXα : ∀ p ∈ N, α p (X p) = 1 ∧ ∀ w, cldD α p (X p) w = 0 := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := hN p hp
    constructor
    · simp only [hX, h2, one_mul, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ h1.2
    · intro w
      have := cldY_ker α p w
      simp only [cldD, hX, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at this ⊢
      rw [← mul_sub, this, mul_zero]
  have hcΦ : Continuous fun q : ℝ × (ℂ × ℝ) => Φ q.1 q.2 := hΦ.continuous
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ z ∈ K, ∀ s : ℝ, |s| < ε → Φ s (z, 0) ∈ N := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ K, Φ s (z, 0) ∈ N := by
      refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
      have hc : Continuous fun q : ℝ × ℂ => Φ q.1 (q.2, 0) :=
        hcΦ.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact hc.continuousAt.eventually (hNo.mem_nhds (by simpa [hΦ0] using hKN ⟨z, hz, rfl⟩))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun z hz s hs => h (by simpa using hs) z hz⟩
  -- the flow preserves `α`
  have hinv : ∀ z ∈ K, ∀ s : ℝ, |s| < ε → ∀ v, α (Φ s (z, 0)) (fderiv ℝ (Φ s) (z, 0) v) = α (z, 0) v := by
    intro z hz s hs v
    have hder : ∀ t : ℝ, |t| < ε → HasDerivAt (fun t => α (Φ t (z, 0)) (fderiv ℝ (Φ t) (z, 0) v)) 0 t := by
      intro t ht
      have hp := hεN z hz t ht
      have hpU := (hN _ hp).1.1
      have d1 : HasFDerivAt α (fderiv ℝ α (Φ t (z, 0))) (Φ t (z, 0)) :=
        ((hα.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
      have d2 := d1.comp_hasDerivAt t (hΦd t (z, 0))
      have d3 := FlowCalculus.spatial_differential_hasDerivAt (fun _ => X) (hXs.comp contDiff_snd) Φ hΦ hΦd
        t (z, 0) v
      have d4 := d2.clm_apply d3
      refine d4.congr_deriv ?_
      set w := fderiv ℝ (Φ t) (z, 0) v
      set p := Φ t (z, 0)
      have e1 : HasFDerivAt (fun q => α q (X q))
          ((α p).comp (fderiv ℝ X p) + (fderiv ℝ α p).flip (X p)) p :=
        d1.clm_apply (hXs.differentiable (by simp) p).hasFDerivAt
      have e2 : (fun q => α q (X q)) =ᶠ[𝓝 p] fun _ => 1 := by
        filter_upwards [hNo.mem_nhds hp] with q hq using (hXα q hq).1
      have e3 := e1.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq e2)
      have e4 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L w) e3
      have e5 := (hXα p hp).2 w
      simp only [cldD, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, Function.comp_apply] at e4 e5 ⊢
      change fderiv ℝ α p (X p) w + α p (fderiv ℝ X p w) = 0
      linarith
    have hconv : Convex ℝ (ball (0 : ℝ) ε) := convex_ball _ _
    have := hconv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun t => α (Φ t (z, 0)) (fderiv ℝ (Φ t) (z, 0) v))
      (fun t ht => (hder t (by simpa using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [fderivWithin_of_isOpen isOpen_ball ht]
        ext; simp [(hder t (by simpa using ht)).deriv]) (mem_ball_self hε)
      (show s ∈ ball (0 : ℝ) ε by simpa using hs)
    simp only [hΦ0] at this
    rw [← this]
    have : Φ 0 = id := funext hΦ0
    rw [this]; simp
  -- orbits do not return
  have hret : ∀ z ∈ K, ∀ s : ℝ, |s| < ε → (Φ s (z, 0)).2 = 0 → s = 0 := by
    intro z hz s hs h0
    by_contra hne
    have hd2 : ∀ t, HasDerivAt (fun t => (Φ t (z, 0)).2) (X (Φ t (z, 0))).2 t := fun t =>
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ)).comp_hasDerivAt t (hΦd t (z, 0))
    have h00 : (Φ 0 (z, 0)).2 = 0 := by rw [hΦ0]
    have hs' := abs_lt.1 hs
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero h
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt) (by rw [h0, h00]) fun t _ => hd2 t
      exact (hN _ (hεN z hz c (abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩))).2.2 hc0
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero h
        (fun t _ => (hd2 t).continuousAt.continuousWithinAt) (by rw [h0, h00]) fun t _ => hd2 t
      exact (hN _ (hεN z hz c (abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩))).2.2 hc0
  refine ⟨ε / 2, half_pos hε, fun h hh hsupp hhε => ?_⟩
  have hh0 : ∀ z ∉ K, h =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds fun h' => hz (hsupp h')] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hinc : ContDiff ℝ ∞ fun z : ℂ => (z, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hincd : ∀ z v : ℂ, fderiv ℝ (fun z : ℂ => (z, (0 : ℝ))) z v = (v, 0) := fun z v => by
    have : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
      (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
    rw [this.fderiv]; simp
  set Θ : ℂ → ℂ × ℝ := fun z => Φ (h z) (z, 0) with hΘ
  have hΘs : ContDiff ℝ ∞ Θ := hΦ.comp (hh.prodMk hinc)
  have hoff : ∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0) := fun z hz => by
    filter_upwards [hh0 z hz] with w hw
    simp only [hΘ, hw, hΦ0]
  have hform : ∀ z v, fderiv ℝ Θ z v = fderiv ℝ h z v • X (Θ z) + fderiv ℝ (Φ (h z)) (z, 0) (v, 0) := by
    intro z v
    have := FlowCalculus.fderiv_comp_time_space_apply Φ h (fun z : ℂ => (z, (0 : ℝ))) z
      (hΦ.differentiable (by simp) _) (hh.differentiable (by simp) z) (hinc.differentiable (by simp) z) v
    rw [(hΦd _ _).deriv, hincd] at this
    exact this
  have hε2 : ∀ z, |h z| < ε := fun z => (hhε z).trans (by linarith)
  have hα1 : ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v := by
    intro z hz v
    have hp := hεN z hz (h z) (hε2 z)
    rw [hform, map_add, map_smul, hinv z hz _ (hε2 z), (hXα _ hp).1, smul_eq_mul, mul_one, add_comm]
  refine ⟨Θ, hΘs, fun z w hzw => ?_, fun z => ?_, hoff, fun z hz => (hN _ (hεN z hz _ (hε2 z))).1.1, hα1⟩
  · have key : ∀ z w : ℂ, z ∈ K → Θ z = Θ w → z = w := by
      intro z w hz hzw
      have h1 : Φ (h z - h w) (z, 0) = (w, 0) := by
        have : Φ (-h w) (Θ z) = Φ (-h w) (Θ w) := by rw [hzw]
        simp only [hΘ, hΦa, neg_add_cancel, hΦ0] at this
        rw [← this]; congr 1; ring
      have h2 := hret z hz (h z - h w) (by
        have := abs_sub (h z) (h w); linarith [hhε z, hhε w]) (by rw [h1])
      rw [h2, hΦ0] at h1
      exact congrArg Prod.fst h1
    by_cases hz : z ∈ K
    · exact key z w hz hzw
    by_cases hw : w ∈ K
    · exact (key w z hw hzw.symm).symm
    · rw [(hoff z hz).eq_of_nhds, (hoff w hw).eq_of_nhds] at hzw
      exact congrArg Prod.fst hzw
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_cases hz : z ∈ K
    · rw [hform] at hv
      have hp : fderiv ℝ (Φ (h z)) (z, 0) (X (z, 0)) = X (Θ z) := by
        have a1 : (fun s => Φ (h z) (Φ s (z, 0))) = fun s => Φ (h z + s) (z, 0) := funext fun s => hΦa _ _ _
        have a2 : HasDerivAt (fun s => Φ (h z) (Φ s (z, 0))) (fderiv ℝ (Φ (h z)) (z, 0) (X (z, 0))) 0 := by
          have b1 : HasFDerivAt (Φ (h z)) (fderiv ℝ (Φ (h z)) (z, 0)) (Φ 0 (z, 0)) := by
            rw [hΦ0]
            exact ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
          have b2 := hΦd 0 (z, 0)
          rw [hΦ0] at b2
          exact b1.comp_hasDerivAt 0 b2
        have a3 : HasDerivAt (fun s => Φ (h z + s) (z, 0)) (X (Θ z)) 0 := by
          have := hΦd (h z + 0) (z, 0)
          have := this.comp_const_add (h z) 0
          simpa [hΘ] using this
        rw [a1] at a2
        exact a2.unique a3
      rw [← hp, ← map_smul, ← map_add] at hv
      have h1 := (injective_iff_map_eq_zero _).1 (hΦi (h z) (z, 0)) _ hv
      have h2 := congrArg Prod.snd h1
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, add_zero, Prod.snd_zero] at h2
      have h3 : fderiv ℝ h z v = 0 := (mul_eq_zero.1 h2).resolve_right (hN _ (hKN ⟨z, hz, rfl⟩)).2.2
      rw [h3, zero_smul, zero_add] at h1
      exact congrArg Prod.fst h1
    · rw [(hoff z hz).fderiv_eq, hincd] at hv
      exact congrArg Prod.fst hv

private theorem exists_embedding_pullback_eq_add_fderiv_aux (α : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] ℝ) (U : Set (ℂ × ℝ)) (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (K : Set ℂ) (hK : IsCompact K) (hKU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U)
    (hdens : ∀ z ∈ K, fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0) ≠ 0)
    (hcont : ∀ z ∈ K,
      (fderiv ℝ α (z, 0) (Complex.I, 0) (0, 1) - fderiv ℝ α (z, 0) (0, 1) (Complex.I, 0)) * α (z, 0) (1, 0) +
      (fderiv ℝ α (z, 0) (0, 1) (1, 0) - fderiv ℝ α (z, 0) (1, 0) (0, 1)) * α (z, 0) (Complex.I, 0) +
      (fderiv ℝ α (z, 0) (1, 0) (Complex.I, 0) - fderiv ℝ α (z, 0) (Complex.I, 0) (1, 0)) * α (z, 0) (0, 1) ≠ 0) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ Θ : ℂ → ℂ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧ (∀ z, Function.Injective (fderiv ℝ Θ z)) ∧
        (∀ z ∉ K, Θ =ᶠ[𝓝 z] fun w => (w, 0)) ∧ (∀ z ∈ K, Θ z ∈ U) ∧
        ∀ z ∈ K, ∀ v, α (Θ z) (fderiv ℝ Θ z v) = α (z, 0) (v, 0) + fderiv ℝ h z v :=
  cld_push α U hU hα K hK hKU hdens (fun z hz => by
    rw [cldY, map_add, map_add, map_smul, map_smul, map_smul]; exact hcont z hz)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem cld_ne_zero {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

/-- Kernel of the derivative of the radial projection. -/
private theorem cld_ker_proj {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) (w : V 1)
    (hw : fderiv ℝ (proj H) x w = 0) : ∃ c : ℝ, w = c • x := by
  have hx0 := cld_ne_zero hH hx
  have hsc : ∀ y : V 1, y ≠ 0 → 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
    intro y hy
    have h : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
    unfold scaleToS
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hexp : ∀ y : V 1, y ≠ 0 → Real.exp (2 * aCoord H y) • proj H y = y := by
    intro y hy
    have h := (hsc y hy).1
    have : Real.exp (2 * aCoord H y) = (scaleToS H y)⁻¹ := by
      rw [aCoord, show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
        Real.exp_neg, Real.exp_log h]
    rw [this, proj, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  have h := contDiffAt_aCoord_proj H hH x hx0
  have d1 : HasFDerivAt (fun y => Real.exp (2 * aCoord H y))
      (Real.exp (2 * aCoord H x) • ((2 : ℝ) • fderiv ℝ (aCoord H) x)) x :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt.const_mul 2).exp
  have d2 := d1.smul (h.2.differentiableAt (by simp)).hasFDerivAt
  have e1 : (fun y => Real.exp (2 * aCoord H y) • proj H y) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy using hexp y hy
  have e2 := d2.unique ((hasFDerivAt_id x).congr_of_eventuallyEq e1)
  have e3 := congrArg (fun L : V 1 →L[ℝ] V 1 => L w) e2
  have hpx : proj H x = x := by simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    hw, smul_zero, zero_add, ContinuousLinearMap.id_apply, hpx] at e3
  exact ⟨_, e3.symm⟩

/-- The cross product of three vectors of `ℝ⁴`. -/
private noncomputable def cldN (x a b : V 1) : V 1 := fun i : Fin 4 =>
  Matrix.det (Matrix.of ![(Pi.single i 1 : Fin 4 → ℝ), (x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)])

private theorem cldN_apply (x a b y : V 1) :
    Matrix.det (Matrix.of ![(y : Fin 4 → ℝ), (x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)]) = dot (cldN x a b) y := by
  change _ = ∑ i : Fin 4, (cldN x a b : Fin 4 → ℝ) i * (y : Fin 4 → ℝ) i
  rw [Fin.sum_univ_four]
  simp only [cldN]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem cldN_ne_zero {x a b : V 1} (h : LinearIndependent ℝ ![(x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)]) :
    cldN x a b ≠ 0 := by
  intro h0
  have hspan : Submodule.span ℝ (range ![(x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)]) ≠ ⊤ := by
    intro ht
    have h1 := finrank_span_eq_card h
    rw [ht, finrank_top] at h1
    simp at h1
  obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hspan)
  have h2 : LinearIndependent ℝ (Fin.cons y ![(x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)] : Fin 4 → Fin 4 → ℝ) :=
    linearIndependent_finCons.2 ⟨h, hy⟩
  have h3 := (Matrix.linearIndependent_rows_iff_isUnit
    (A := Matrix.of ![(y : Fin 4 → ℝ), (x : Fin 4 → ℝ), (a : Fin 4 → ℝ), (b : Fin 4 → ℝ)])).1 h2
  have h4 := (Matrix.isUnit_iff_isUnit_det _).1 h3
  rw [cldN_apply, h0] at h4
  simp [dot] at h4

/-- An injective derivative gives local injectivity. -/
private theorem cld_loc_inj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (x : E) (hf : ContDiffAt ℝ ∞ f x)
    (hi : Function.Injective (fderiv ℝ f x)) : ∃ u ∈ 𝓝 x, InjOn f u := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ f x : E →ₗ[ℝ] F) (LinearMap.ker_eq_bot.2 hi)
  set L' : F →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have h1 := L'.hasStrictFDerivAt.comp x (hf.hasStrictFDerivAt (by simp))
  have h2 : L'.comp (fderiv ℝ f x) = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    ext v
    exact congrArg (fun M : E →ₗ[ℝ] E => M v) hL
  rw [h2] at h1
  refine ⟨_, (h1.toOpenPartialHomeomorph _).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, fun a ha b hb hab => ?_⟩
  exact (h1.toOpenPartialHomeomorph _).injOn ha hb (by
    simp only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, Function.comp, hab])

/-- Thickening of an immersed disk inside the level. -/
private theorem cld_thick (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ R : ℝ)
    (he : IsImmersedDisk H e ρ) (hRρ : R < ρ) :
    ∃ (P : ℂ × ℝ → V 1) (U : Set (ℂ × ℝ)), IsOpen U ∧ (∀ z ∈ closedBall (0 : ℂ) R, (z, (0 : ℝ)) ∈ U) ∧
      ContDiffOn ℝ ∞ P U ∧ (∀ p ∈ U, H (P p) = 1) ∧ (∀ z ∈ ball (0 : ℂ) ρ, P (z, 0) = e z) ∧
      (∀ p ∈ U, Function.Injective (fderiv ℝ P p)) ∧ (InjOn e (ball 0 ρ) → InjOn P U) := by
  obtain ⟨hes, hρ, hmap, hdinj⟩ := he
  have hed : Differentiable ℝ e := hes.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hdH : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hmap hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  set n : ℂ → V 1 := fun z => cldN (e z) (ds e z) (dt e z) with hn
  have hns : ContDiff ℝ ∞ n := by
    have h1 : ContDiff ℝ ∞ (ds e) := (hes.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ (dt e) := (hes.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [contDiff_pi] at h1 h2
    have h3 := contDiff_pi.1 hes
    refine contDiff_pi.2 fun i => ?_
    change ContDiff ℝ ∞ fun z => Matrix.det (Matrix.of ![(Pi.single i 1 : Fin 4 → ℝ), (e z : Fin 4 → ℝ), (ds e z : Fin 4 → ℝ), (dt e z : Fin 4 → ℝ)])
    simp only [Matrix.det_apply']
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun j _ => ?_)
    generalize σ j = k
    fin_cases k
    · exact (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ => (Pi.single i 1 : Fin 4 → ℝ) j)
    · exact h3 _
    · exact h1 _
    · exact h2 _
  set T : ℂ × ℝ → V 1 := fun p => e p.1 + p.2 • n p.1 with hT
  have hTs : ContDiff ℝ ∞ T := (hes.comp contDiff_fst).add (contDiff_snd.smul (hns.comp contDiff_fst))
  set U₀ : Set (ℂ × ℝ) := {p | T p ≠ 0} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_ne.preimage hTs.continuous
  set P : ℂ × ℝ → V 1 := fun p => proj H (T p) with hP
  have hPs : ∀ p ∈ U₀, ContDiffAt ℝ ∞ P p := fun p hp =>
    (contDiffAt_aCoord_proj H hH _ hp).2.comp p hTs.contDiffAt
  have hT0 : ∀ z, T (z, 0) = e z := fun z => by simp [hT]
  have hz0 : ∀ z ∈ ball (0 : ℂ) ρ, (z, (0 : ℝ)) ∈ U₀ := fun z hz => by
    simp only [hU₀, mem_setOf_eq, hT0]; exact cld_ne_zero hH (hmap hz)
  have hP0 : ∀ z ∈ ball (0 : ℂ) ρ, P (z, 0) = e z := fun z hz => by
    simp only [hP, hT0]
    simpa using proj_smul_eq_of_mem_energySurface H hH (e z) (hmap hz) 1 one_pos
  have hTd : ∀ z (w : ℂ × ℝ), fderiv ℝ T (z, 0) w = fderiv ℝ e z w.1 + w.2 • n z := by
    intro z w
    have h1 : HasFDerivAt (fun p : ℂ × ℝ => e p.1) ((fderiv ℝ e z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, (0 : ℝ)) :=
      HasFDerivAt.comp (g := e) (f := Prod.fst) (z, (0 : ℝ)) (hed z).hasFDerivAt hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℂ × ℝ => n p.1) ((fderiv ℝ n z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, (0 : ℝ)) :=
      HasFDerivAt.comp (g := n) (f := Prod.fst) (z, (0 : ℝ)) (hns.differentiable (by simp) z).hasFDerivAt hasFDerivAt_fst
    have h3 : HasFDerivAt (fun p : ℂ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (z, (0 : ℝ)) := hasFDerivAt_snd
    have h4 := h1.add (h3.smul h2)
    have h5 : fderiv ℝ T (z, 0) = _ := h4.fderiv
    rw [h5]
    simp
  have hPinj : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ P (z, 0)) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hx : H (e z) = 1 := hmap hz
    have h1 : fderiv ℝ P (z, 0) = (fderiv ℝ (proj H) (T (z, 0))).comp (fderiv ℝ T (z, 0)) :=
      fderiv_comp (z, (0 : ℝ)) ((contDiffAt_aCoord_proj H hH _ (hz0 z hz)).2.differentiableAt (by simp))
        (hTs.differentiable (by simp) _)
    rw [h1, ContinuousLinearMap.comp_apply, hT0] at hw
    obtain ⟨c, hc⟩ := cld_ker_proj hH hx _ hw
    rw [hTd] at hc
    have hli : LinearIndependent ℝ ![(e z : Fin 4 → ℝ), (ds e z : Fin 4 → ℝ), (dt e z : Fin 4 → ℝ)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have hg' : g 0 • e z + (g 1 • ds e z + g 2 • dt e z) = 0 := by rw [← add_assoc]; exact hg
      have k1 := congrArg (fderiv ℝ H (e z)) hg'
      rw [map_add, map_smul, map_add, map_smul, map_smul, map_zero, ds, dt, hdH z hz, hdH z hz, smul_zero, smul_zero,
        add_zero, add_zero, smul_eq_mul] at k1
      have g0 : g 0 = 0 := (mul_eq_zero.1 k1).resolve_right (hH.2.2 _ hx).ne'
      rw [g0, zero_smul, zero_add] at hg'
      have k2 : fderiv ℝ e z (g 1 • (1 : ℂ) + g 2 • Complex.I) = 0 := by
        rw [map_add, map_smul, map_smul]; exact hg'
      have k3 := (injective_iff_map_eq_zero _).1 (hdinj z hz) _ k2
      have g1 : g 1 = 0 := by simpa using congrArg Complex.re k3
      have g2 : g 2 = 0 := by simpa using congrArg Complex.im k3
      intro i
      fin_cases i
      · exact g0
      · exact g1
      · exact g2
    have hN := cldN_ne_zero hli
    have ha : ∀ y, dot (n z) y = Matrix.det (Matrix.of ![(y : Fin 4 → ℝ), (e z : Fin 4 → ℝ), (ds e z : Fin 4 → ℝ), (dt e z : Fin 4 → ℝ)]) :=
      fun y => (cldN_apply _ _ _ _).symm
    have hdl : ∀ (u v : V 1) (s t : ℝ), dot (n z) (s • u + t • v) = s * dot (n z) u + t * dot (n z) v := by
      intro u v s t
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hx1 : dot (n z) (e z) = 0 := by rw [ha]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
    have ha1 : dot (n z) (ds e z) = 0 := by rw [ha]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    have hb1 : dot (n z) (dt e z) = 0 := by rw [ha]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
    have hwd : fderiv ℝ e z w.1 = w.1.re • ds e z + w.1.im • dt e z := by
      conv_lhs => rw [show w.1 = w.1.re • (1 : ℂ) + w.1.im • Complex.I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]; rfl
    have hnn : 0 < dot (n z) (n z) := by
      have h0 : 0 ≤ dot (n z) (n z) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne h0 fun h => hN ?_
      funext i
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h.symm i (Finset.mem_univ i))
    have hs : w.2 = 0 := by
      have h2 := congrArg (dot (n z)) hc
      rw [hwd] at h2
      have h3 := hdl (w.1.re • ds e z + w.1.im • dt e z) (n z) 1 w.2
      rw [one_smul, one_mul, hdl, ha1, hb1] at h3
      have h4 := hdl (e z) (e z) c 0
      rw [zero_smul, add_zero, hx1] at h4
      rw [h3, h4] at h2
      have : w.2 * dot (n z) (n z) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hnn.ne'
    rw [hs, zero_smul, add_zero] at hc
    have h5 := hdH z hz w.1
    rw [hc, map_smul, smul_eq_mul] at h5
    have hc0 : c = 0 := (mul_eq_zero.1 h5).resolve_right (hH.2.2 _ hx).ne'
    rw [hc0, zero_smul] at hc
    exact Prod.ext ((injective_iff_map_eq_zero _).1 (hdinj z hz) _ hc) hs
  set K₀ : Set (ℂ × ℝ) := (fun z : ℂ => (z, (0 : ℝ))) '' closedBall 0 R with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_closedBall _ _).image (by fun_prop)
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  have hev : ∀ᶠ p in 𝓝ˢ K₀, p ∈ U₀ ∧ Function.Injective (fderiv ℝ P p) := by
    rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨z, hz, rfl⟩
    have h0 := hz0 z (hsub hz)
    refine (Filter.eventually_of_mem (hU₀o.mem_nhds h0) fun _ h => h).and ?_
    have hc : ContinuousAt (fderiv ℝ P) (z, 0) := ((hPs _ h0).fderiv_right (m := 0) (by simp)).continuousAt
    exact hc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (hPinj z (hsub hz)))
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ 𝓝ˢ K₀, InjOn e (ball 0 ρ) → InjOn P t := by
    by_cases hi : InjOn e (ball 0 ρ)
    · obtain ⟨t, ht, h⟩ := InjOn.exists_mem_nhdsSet (f := P) (s := K₀) (by
        rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
        rw [hP0 z (hsub hz), hP0 w (hsub hw)] at h
        rw [hi (hsub hz) (hsub hw) h]) hK₀c
        (by rintro _ ⟨z, hz, rfl⟩; exact (hPs _ (hz0 z (hsub hz))).continuousAt)
        (by rintro _ ⟨z, hz, rfl⟩; exact cld_loc_inj P _ (hPs _ (hz0 z (hsub hz))) (hPinj z (hsub hz)))
      exact ⟨t, ht, fun _ => h⟩
    · exact ⟨univ, univ_mem, fun h => absurd h hi⟩
  obtain ⟨U, hUo, hKU, hU⟩ := eventually_nhdsSet_iff_exists.1 (hev.and (Filter.eventually_of_mem ht fun _ h => h))
  exact ⟨P, U, hUo, fun z hz => hKU ⟨z, hz, rfl⟩, fun p hp => (hPs p (hU p hp).1.1).contDiffWithinAt,
    fun p hp => proj_mem_energySurface H hH _ (hU p hp).1.1, hP0, fun p hp => (hU p hp).1.2,
    fun hi => (hti hi).mono fun p hp => (hU p hp).2⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem cld_omega (u v : V 1) : omega0 u v = u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2) := by
  change (∑ k : Fin 4, (j0 u : Fin 4 → ℝ) k * (v : Fin 4 → ℝ) k) = _
  rw [Fin.sum_univ_four]
  simp [j0]
  ring

/-- `λ₀` as a continuous bilinear map. -/
private noncomputable def cldL : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (V 1 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V 1 →L[ℝ] ℝ)).toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun x v : V 1 => liouville x v)
      (fun a b c => by simp only [liouville, cld_omega, Pi.add_apply]; ring)
      (fun a b c => by simp only [liouville, cld_omega, Pi.smul_apply, smul_eq_mul]; ring)
      (fun a b c => by simp only [liouville, cld_omega, Pi.add_apply]; ring)
      (fun a b c => by simp only [liouville, cld_omega, Pi.smul_apply, smul_eq_mul]; ring))

private theorem cldL_apply (x v : V 1) : cldL x v = liouville x v := rfl

/-- The scaled pullback of `λ₀`. -/
private noncomputable def cldα (W : ℂ → ℝ) (P : ℂ × ℝ → V 1) (p : ℂ × ℝ) : (ℂ × ℝ) →L[ℝ] ℝ :=
  W p.1 • (cldL (P p)).comp (fderiv ℝ P p)

private theorem cldα_apply (W : ℂ → ℝ) (P : ℂ × ℝ → V 1) (p w : ℂ × ℝ) :
    cldα W P p w = W p.1 * liouville (P p) (fderiv ℝ P p w) := rfl

private theorem cldα_smooth {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) {P : ℂ × ℝ → V 1} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) : ContDiffOn ℝ ∞ (cldα W P) U :=
  ((hW.comp contDiff_fst).contDiffOn).smul
    ((cldL.contDiff.comp_contDiffOn hP).clm_comp (hP.fderiv_of_isOpen hU (by simp)))

private theorem cldα_D {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) {P : ℂ × ℝ → V 1} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) (p : ℂ × ℝ) (hp : p ∈ U) (u w : ℂ × ℝ) :
    cldD (cldα W P) p u w = W p.1 * omega0 (fderiv ℝ P p u) (fderiv ℝ P p w) +
      fderiv ℝ W p.1 u.1 * liouville (P p) (fderiv ℝ P p w) -
      fderiv ℝ W p.1 w.1 * liouville (P p) (fderiv ℝ P p u) := by
  have hPp : ContDiffAt ℝ ∞ P p := hP.contDiffAt (hU.mem_nhds hp)
  have d1 : HasFDerivAt (fun q : ℂ × ℝ => W q.1) ((fderiv ℝ W p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (hW.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have d2 : HasFDerivAt P (fderiv ℝ P p) p := (hPp.differentiableAt (by simp)).hasFDerivAt
  have d3 : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) p) p :=
    ((hPp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d0 : HasFDerivAt (cldα W P) (fderiv ℝ (cldα W P) p) p :=
    (((cldα_smooth hW hU hP).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ u w, fderiv ℝ (cldα W P) p u w = W p.1 * (liouville (fderiv ℝ P p u) (fderiv ℝ P p w) +
      liouville (P p) (fderiv ℝ (fderiv ℝ P) p u w)) + fderiv ℝ W p.1 u.1 * liouville (P p) (fderiv ℝ P p w) := by
    intro u w
    have e1 := d0.clm_apply (hasFDerivAt_const w p)
    have e2 := (cldL.hasFDerivAt.comp p d2).clm_apply (d3.clm_apply (hasFDerivAt_const w p))
    have e3 := d1.mul e2
    have e4 : (fun q => cldα W P q w) = fun q => W q.1 * (cldL (P q)) (fderiv ℝ P q w) := rfl
    have e5 := e1.unique (by rw [e4]; exact e3)
    have e6 := congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℝ => L u) e5
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', cldL_apply, Function.comp_apply] at e6
    rw [e6]; ring
  have hsym : fderiv ℝ (fderiv ℝ P) p u w = fderiv ℝ (fderiv ℝ P) p w u :=
    (hPp.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq u w
  rw [cldD, key, key, hsym]
  simp only [liouville, cld_omega]
  ring

private theorem exists_immersedDisk_smul_charField_add_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (W : ℂ → ℝ) (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) (K : Set ℂ) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r)
    (hdiv : ∀ z ∈ K, (fderiv ℝ (fun w => W w • charField e w) z 1).re +
      (fderiv ℝ (fun w => W w • charField e w) z Complex.I).im ≠ 0)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e K O) :
    ∃ ε > 0, ∀ h : ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K → (∀ z, |h z| < ε) →
      ∃ (e' : ℂ → V 1) (g : ℂ → ℝ), IsImmersedDisk H e' r ∧
        (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ MapsTo e' K O ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
        ∀ z ∈ ball (0 : ℂ) r, 0 < g z ∧
          charField e' z = g z • (W z • charField e z + (⟨dt h z, -ds h z⟩ : ℂ)) := by
  classical
  obtain ⟨P, U₀, hU₀, hzU₀, hP₀, hPH₀, hPe, hPi₀, hPinj₀⟩ := cld_thick H hH e ρ r he hrρ
  obtain ⟨hes, hρ, hmap, hdinj⟩ := id he
  set U : Set (ℂ × ℝ) := U₀ ∩ P ⁻¹' O with hUdef
  have hU : IsOpen U := hP₀.continuousOn.isOpen_inter_preimage hU₀ hO
  have hP : ContDiffOn ℝ ∞ P U := hP₀.mono inter_subset_left
  have hKρ : ∀ z ∈ K, z ∈ ball (0 : ℂ) ρ := fun z hz => ball_subset_ball hrρ.le (hKr hz)
  have hzU : ∀ z ∈ K, (z, (0 : ℝ)) ∈ U := fun z hz =>
    ⟨hzU₀ z (ball_subset_closedBall (hKr hz)), by change P (z, 0) ∈ O; rw [hPe z (hKρ z hz)]; exact heO hz⟩
  have hed : Differentiable ℝ e := hes.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hinc : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z := fun z =>
    (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
  have hPd0 : ∀ z ∈ ball (0 : ℂ) ρ, (z, (0 : ℝ)) ∈ U₀ → ∀ v, fderiv ℝ P (z, 0) (v, 0) = fderiv ℝ e z v := by
    intro z hz hzU v
    have h1 := (((hP₀.contDiffAt (hU₀.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt).comp z (hinc z)
    have h2 : P ∘ (fun z : ℂ => (z, (0 : ℝ))) =ᶠ[𝓝 z] e := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hPe w hw
    have h3 := h1.unique ((hed z).hasFDerivAt.congr_of_eventuallyEq h2)
    simpa using congrArg (fun L : ℂ →L[ℝ] V 1 => L v) h3
  set α := cldα W P with hα
  have hαs : ContDiffOn ℝ ∞ α U := cldα_smooth hW hU hP
  have hα0 : ∀ z ∈ ball (0 : ℂ) ρ, (z, (0 : ℝ)) ∈ U₀ → ∀ v, α (z, 0) (v, 0) = W z * liouville (e z) (fderiv ℝ e z v) := by
    intro z hz hzU v
    rw [hα, cldα_apply, hPd0 z hz hzU, hPe z hz]
  -- density
  have hdens : ∀ z ∈ K, cldD α (z, 0) cldA cldB ≠ 0 := by
    intro z hz
    convert hdiv z hz using 1
    have hzρ := hKρ z hz
    have hWV : Differentiable ℝ (fun w => W w • charField e w) :=
      (hW.smul (contDiff_charField e hes)).differentiable (by simp)
    have hα' : ∀ v : ℂ × ℝ, HasFDerivAt (fun w : ℂ => α (w, 0) v)
        (((fderiv ℝ α (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)).flip v) z := by
      intro v
      have h1 := (((hαs.contDiffAt (hU.mem_nhds (hzU z hz))).differentiableAt (by simp)).hasFDerivAt).comp z (hinc z)
      have h2 := h1.clm_apply (hasFDerivAt_const v z)
      refine h2.congr_fderiv ?_
      ext <;> simp
    have hev : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) ρ ∧ (w, (0 : ℝ)) ∈ U₀ := by
      refine (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzρ) fun _ h => h).and ?_
      exact (continuous_id.prodMk continuous_const).continuousAt.eventually (hU₀.mem_nhds (hzU z hz).1)
    have hre : HasFDerivAt (fun w => (W w • charField e w).re) (Complex.reCLM.comp (fderiv ℝ (fun w => W w • charField e w) z)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hWV z).hasFDerivAt
    have him : HasFDerivAt (fun w => (W w • charField e w).im) (Complex.imCLM.comp (fderiv ℝ (fun w => W w • charField e w) z)) z :=
      Complex.imCLM.hasFDerivAt.comp z (hWV z).hasFDerivAt
    have e1 := (hα' cldB).unique (hre.congr_of_eventuallyEq (by
      filter_upwards [hev] with w hw
      rw [cldB, hα0 w hw.1 hw.2]; simp [charField, dt]))
    have e2 := (hα' cldA).unique (him.neg.congr_of_eventuallyEq (by
      filter_upwards [hev] with w hw
      rw [cldA, hα0 w hw.1 hw.2]; simp [charField, ds]))
    have e1' := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) e1
    have e2' := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) e2
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.neg_apply, Complex.reCLM_apply, Complex.imCLM_apply] at e1' e2'
    rw [cldD, show (cldA : ℂ × ℝ) = ((1 : ℂ), 0) from rfl, show (cldB : ℂ × ℝ) = (Complex.I, 0) from rfl] at *
    linarith
  -- contact condition
  have hcont : ∀ z ∈ K, α (z, 0) (cldY α (z, 0)) ≠ 0 := by
    intro z hz h0
    have hp := hzU z hz
    have hHx : H (P (z, 0)) = 1 := hPH₀ _ hp.1
    have hPd := ((hP.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    set Y := cldY α (z, 0) with hYd
    set L := fderiv ℝ P (z, 0) with hL
    set x := P (z, 0) with hx
    have hY0 : Y ≠ 0 := fun h => hdens z hz (by rw [← cldY_snd, ← hYd, h]; rfl)
    have hLi : Function.Injective L := hPi₀ _ hp.1
    have hHL : ∀ w, fderiv ℝ H x (L w) = 0 := by
      intro w
      have hev : (H ∘ P) =ᶠ[𝓝 (z, 0)] fun _ => (1 : ℝ) := by
        filter_upwards [hU.mem_nhds hp] with y hy using hPH₀ y hy.1
      have h1 := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (hHd _) hPd] at h1
      simpa using congrArg (fun M : (ℂ × ℝ) →L[ℝ] ℝ => M w) h1
    have hdHx := hH.2.2 x hHx
    have hsurj : ∀ v, fderiv ℝ H x v = 0 → ∃ w, L w = v := by
      have h1 : LinearMap.range (L : (ℂ × ℝ) →ₗ[ℝ] V 1) ≤ LinearMap.ker (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ) := by
        rintro _ ⟨w, rfl⟩; exact hHL w
      have h2 : Module.finrank ℝ (LinearMap.range (L : (ℂ × ℝ) →ₗ[ℝ] V 1)) = 3 := by
        rw [LinearMap.finrank_range_of_inj hLi]
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      have h3 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ)
      have h4 : Module.finrank ℝ (V 1) = 4 := by simp [V]
      have h5 : 0 < Module.finrank ℝ (LinearMap.range (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        exact ⟨⟨_, ⟨x, rfl⟩⟩, fun h => hdHx.ne' (congrArg Subtype.val h)⟩
      have h6 := Submodule.eq_of_le_of_finrank_le h1 (by omega)
      intro v hv
      have : v ∈ LinearMap.ker (fderiv ℝ H x : V 1 →ₗ[ℝ] ℝ) := hv
      rw [← h6] at this
      exact this
    have hW1 := hW0 z
    have hlY : liouville x (L Y) = 0 := by
      have : W z * liouville x (L Y) = 0 := h0
      exact (mul_eq_zero.1 this).resolve_left hW1.ne'
    have hdY : ∀ w, W z * omega0 (L Y) (L w) + fderiv ℝ W z Y.1 * liouville x (L w) = 0 := by
      intro w
      have h1 := cldY_ker α (z, 0) w
      rw [← hYd, hα, cldα_D hW hU hP _ hp] at h1
      change W z * omega0 (L Y) (L w) + fderiv ℝ W z Y.1 * liouville x (L w) - fderiv ℝ W z w.1 * liouville x (L Y) = 0 at h1
      rw [hlY] at h1; linarith
    obtain ⟨-, hR1, hR2, hR3⟩ := reeb_spec H hH x hHx
    obtain ⟨ρ', hρ'⟩ := hsurj _ hR2
    have hdW : fderiv ℝ W z Y.1 = 0 := by
      have h1 := hdY ρ'
      rw [hρ', omega0_antisymm, hR3 _ (hHL Y), hR1] at h1; linarith
    have hom : ∀ v, omega0 (L Y) v = 0 := by
      intro v
      set c := fderiv ℝ H x v / fderiv ℝ H x x with hc
      obtain ⟨w, hw⟩ := hsurj (v - c • x) (by
        rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hdHx.ne', sub_self])
      have h1 := hdY w
      rw [hw, hdW, zero_mul, add_zero] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hW1.ne'
      have h3 : omega0 x (L Y) = 0 := by rw [liouville] at hlY; linarith
      simp only [cld_omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
      linear_combination h2 - c * h3
    have hLY : L Y = 0 := by
      funext i
      change Fin 4 at i
      have k0 := hom (Pi.single (0 : Fin 4) 1)
      have k1 := hom (Pi.single (1 : Fin 4) 1)
      have k2 := hom (Pi.single (2 : Fin 4) 1)
      have k3 := hom (Pi.single (3 : Fin 4) 1)
      rw [cld_omega] at k0 k1 k2 k3
      fin_cases i
      · simpa using k1
      · simpa using k0
      · simpa using k3
      · simpa using k2
    exact hY0 ((injective_iff_map_eq_zero _).1 hLi _ hLY)
  obtain ⟨ε, hε, hpush⟩ := cld_push α U hU hαs K hK hzU hdens hcont
  refine ⟨ε, hε, fun h hh hsupp hhε => ?_⟩
  obtain ⟨Θ, hΘ, hΘi, hΘd, hoff, hΘU, hΘα⟩ := hpush h hh hsupp hhε
  set e' : ℂ → V 1 := fun z => if z ∈ K then P (Θ z) else e z with he'
  have hloc : ∀ z ∉ K, e' =ᶠ[𝓝 z] e := fun z hz => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact if_neg hw
  have hΘU₀ : ∀ z ∈ ball (0 : ℂ) r, Θ z ∈ U₀ := fun z hz => by
    by_cases hzK : z ∈ K
    · exact (hΘU z hzK).1
    · rw [(hoff z hzK).eq_of_nhds]; exact hzU₀ z (ball_subset_closedBall hz)
  have hin : ∀ z ∈ ball (0 : ℂ) r, e' z = P (Θ z) := fun z hz => by
    by_cases hzK : z ∈ K
    · exact if_pos hzK
    · rw [(hoff z hzK).eq_of_nhds, hPe z (ball_subset_ball hrρ.le hz)]; exact if_neg hzK
  have hin' : ∀ z ∈ ball (0 : ℂ) r, e' =ᶠ[𝓝 z] P ∘ Θ := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hin w hw
  have hPΘ : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ P (Θ z) := fun z hz => hP₀.contDiffAt (hU₀.mem_nhds (hΘU₀ z hz))
  have hed' : ∀ z ∈ ball (0 : ℂ) r, ∀ v, fderiv ℝ e' z v = fderiv ℝ P (Θ z) (fderiv ℝ Θ z v) := fun z hz v => by
    rw [(hin' z hz).fderiv_eq, fderiv_comp z ((hPΘ z hz).differentiableAt (by simp)) (hΘ.differentiable (by simp) z)]
    rfl
  refine ⟨e', fun z => (W (Θ z).1)⁻¹ * (if z ∈ K then 1 else (W (Θ z).1) * (W z)⁻¹), ⟨?_, hr, fun z hz => ?_, fun z hz => ?_⟩,
    fun hi z hz w hw hzw => ?_, fun z hz => ?_, hloc, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) r
    · exact ((hPΘ z hz).comp z hΘ.contDiffAt).congr_of_eventuallyEq (hin' z hz)
    · exact hes.contDiffAt.congr_of_eventuallyEq (hloc z fun h => hz (hKr h))
  · change H (e' z) = 1; rw [hin z hz]; exact hPH₀ _ (hΘU₀ z hz)
  · intro v w hvw
    rw [hed' z hz, hed' z hz] at hvw
    exact hΘd z (hPi₀ _ (hΘU₀ z hz) hvw)
  · rw [hin z hz, hin w hw] at hzw
    exact hΘi (hPinj₀ hi (hΘU₀ z hz) (hΘU₀ w hw) hzw)
  · rw [hin z (hKr hz)]; exact (hΘU z hz).2
  · have hWz := hW0 z
    by_cases hzK : z ∈ K
    · have hWΘ := hW0 (Θ z).1
      simp only [hzK, if_true, mul_one]
      refine ⟨by positivity, ?_⟩
      have key : ∀ v, liouville (e' z) (fderiv ℝ e' z v) =
          (W (Θ z).1)⁻¹ * (W z * liouville (e z) (fderiv ℝ e z v) + fderiv ℝ h z v) := by
        intro v
        have h1 := hΘα z hzK v
        rw [hα0 z (hKρ z hzK) (hzU z hzK).1, hα, cldα_apply] at h1
        rw [hin z hz, hed' z hz, ← h1, inv_mul_cancel_left₀ hWΘ.ne']
      apply Complex.ext
      · simp only [charField, dt, key, Complex.smul_re, Complex.add_re, smul_eq_mul]
      · simp only [charField, ds, key, Complex.smul_im, Complex.add_im, smul_eq_mul]; ring
    · have hWΘ := hW0 (Θ z).1
      simp only [hzK, if_false]
      rw [inv_mul_cancel_left₀ hWΘ.ne']
      refine ⟨by positivity, ?_⟩
      have h1 := (hloc z hzK).fderiv_eq (𝕜 := ℝ)
      have h2 : fderiv ℝ h z = 0 := by
        have : h =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds fun h' => hzK (hsupp h')] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [this.fderiv_eq]; simp
      have h3 := (hloc z hzK).eq_of_nhds
      have h4 : (⟨dt h z, -ds h z⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [dt, ds, h2]
      rw [h4, add_zero, smul_smul, inv_mul_cancel₀ hWz.ne', one_smul]
      apply Complex.ext <;> simp [charField, dt, ds, h1, h3]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

private theorem clds_liouville_add_smul {n : ℕ} (x u v : V n) (a : ℝ) :
    liouville x (a • u + v) = a * liouville x u + liouville x v := by
  unfold liouville omega0 dot
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add, add_div, mul_div_assoc, mul_left_comm]
  rw [← Finset.mul_sum]; ring

/-- A smooth family of functions vanishing at the parameter `0` and off a compact set is `C^k`-small. -/
private theorem clds_small {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : P × ℂ → E) (hD : ContDiff ℝ ∞ D) (h0 : ∀ z, D (0, z) = 0) (K : Set ℂ)
    (hK : IsCompact K) (hoff : ∀ p, ∀ z ∉ K, (fun w => D (p, w)) =ᶠ[𝓝 z] fun _ => 0) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => D (p, w)) z‖ ≤ ε := by
  have hform : ∀ (m : ℕ) (p : P) (z : ℂ), iteratedFDeriv ℝ m (fun w => D (p, w)) z =
      (iteratedFDeriv ℝ m D (p, z)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P ℂ := by
    intro m p z
    have h1 : (fun w => D (p, w)) = (fun q => D ((p, 0) + q)) ∘ ContinuousLinearMap.inr ℝ P ℂ := by
      funext w; simp
    have h2 : ContDiff ℝ ∞ fun q : P × ℂ => D ((p, 0) + q) :=
      hD.comp (contDiff_const.add contDiff_id)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 z (i := m) (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp
  have hm : ∀ m : ℕ, ∀ᶠ p in 𝓝 (0 : P), ∀ z ∈ K, ‖iteratedFDeriv ℝ m (fun w => D (p, w)) z‖ < ε := by
    intro m
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : Continuous (iteratedFDeriv ℝ m D) :=
      hD.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    have hc2 : Continuous fun q : P × ℂ => ‖iteratedFDeriv ℝ m D q - iteratedFDeriv ℝ m D (0, q.2)‖ :=
      (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
    have hev := (hc2.tendsto ((0 : P), z)).eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [hev] with q hq
    refine lt_of_le_of_lt ?_ hq
    have hz : iteratedFDeriv ℝ m (fun w => D ((0 : P), w)) q.2 = 0 := by
      have : (fun w => D ((0 : P), w)) = fun _ => 0 := funext h0
      rw [this]
      exact congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (n := m)) q.2
    have h3 : iteratedFDeriv ℝ m (fun w => D (q.1, w)) q.2 =
        (iteratedFDeriv ℝ m D q - iteratedFDeriv ℝ m D (0, q.2)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inr ℝ P ℂ := by
      rw [← sub_zero (iteratedFDeriv ℝ m (fun w => D (q.1, w)) q.2), ← hz, hform, hform]
      rfl
    rw [h3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ P ℂ
  have hall : ∀ᶠ p in 𝓝 (0 : P), ∀ m ∈ Finset.range (k + 1), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (fun w => D (p, w)) z‖ < ε :=
    (Finset.eventually_all _).2 fun m _ => hm m
  filter_upwards [hall] with p hp m hmk z
  by_cases hz : z ∈ K
  · exact (hp m (Finset.mem_range.2 (by omega)) z hz).le
  · rw [((hoff p z hz).iteratedFDeriv ℝ m).eq_of_nhds]
    have := congrFun (iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℂ) (F := E) (n := m)) z
    rw [show iteratedFDeriv ℝ m (fun _ : ℂ => (0 : E)) z = 0 from this, norm_zero]
    exact hε.le

private theorem cld_small (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsImmersedDisk H e ρ) (r : ℝ) (hr : 1 < r) (hrρ : r < ρ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : P → ℂ → ℝ)
    (hh : ContDiff ℝ ∞ fun q : P × ℂ => h q.1 q.2) (hh0 : ∀ z, h 0 z = 0) (K : Set ℂ)
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hsupp : ∀ p, tsupport (h p) ⊆ K) (k : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : P), ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧
      (Set.InjOn e (ball 0 ρ) → Set.InjOn e' (ball 0 r)) ∧ (∀ z ∉ K, e' =ᶠ[𝓝 z] e) ∧
      (∀ m ≤ k, ∀ z, ‖iteratedFDeriv ℝ m (fun w => e' w - e w) z‖ ≤ ε) ∧
      ∀ z, charField e' z = charField e z + (⟨dt (h p) z, -ds (h p) z⟩ : ℂ) := by
  obtain ⟨hecd, -, heS, heD⟩ := he
  obtain ⟨Φ, hΦ, hΦ0, -, -, hΦH, hΦS⟩ := exists_reebFlow H hH
  have hr0 : 0 < r := by linarith
  have hed : Differentiable ℝ e := hecd.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hKρ : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) r) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ hr0.ne']; exact nonempty_ball.2 hr0)
  have hdH : ∀ z ∈ ball (0 : ℂ) ρ, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using heS hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  obtain ⟨δ₁, hδ₁, hstab₁⟩ : ∃ δ > 0, Set.InjOn e (ball 0 ρ) → ∀ e' : ℂ → V 1, DifferentiableOn ℝ e' (closedBall (0 : ℂ) r) →
      (∀ z ∈ closedBall (0 : ℂ) r, ‖e' z - e z‖ ≤ δ ∧
        ‖fderivWithin ℝ e' (closedBall (0 : ℂ) r) z - fderivWithin ℝ e (closedBall (0 : ℂ) r) z‖ ≤ δ) →
      Set.InjOn e' (closedBall (0 : ℂ) r) := by
    by_cases hi : Set.InjOn e (ball 0 ρ)
    · obtain ⟨δ, hδ, h⟩ := exists_injOn_of_norm_fderivWithin_sub_le (closedBall (0 : ℂ) r)
        (isCompact_closedBall 0 r) (convex_closedBall _ _) hu e (hecd.of_le (by simp)).contDiffOn
        (hi.mono hKρ) (fun z hz => by
          rw [(hed z).fderivWithin (hu z hz)]; exact heD z (hKρ hz))
      exact ⟨δ, hδ, fun _ e' h1 h2 => (h e' h1 h2).1⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  have hfc : Continuous (fderiv ℝ e) := hecd.continuous_fderiv (by simp)
  obtain ⟨δ₂, hδ₂, hstab₂⟩ := ((isCompact_closedBall (0 : ℂ) r).image hfc).exists_cthickening_subset_open
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := ℂ) (F := V 1))
    (by rintro _ ⟨z, hz, rfl⟩; exact heD z (hKρ hz))
  set δ := min δ₁ δ₂ with hδd
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set D : P × ℂ → V 1 := fun q => Φ (h q.1 q.2) (e q.2) - e q.2 with hDd
  have hDc : ContDiff ℝ ∞ D := by
    have h1 : ContDiff ℝ ∞ fun q : P × ℂ => e q.2 := hecd.comp contDiff_snd
    exact (hΦ.comp (hh.prodMk h1)).sub h1
  have hpc : ∀ p, ContDiff ℝ ∞ (h p) := fun p => hh.comp (contDiff_const.prodMk contDiff_id)
  have hoff0 : ∀ p, ∀ z ∉ K, h p =ᶠ[𝓝 z] fun _ => 0 := fun p z hz => by
    filter_upwards [(isClosed_tsupport (h p)).isOpen_compl.mem_nhds fun h' => hz (hsupp p h')] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hoff : ∀ p, ∀ z ∉ K, (fun w => D (p, w)) =ᶠ[𝓝 z] fun _ => 0 := fun p z hz => by
    filter_upwards [hoff0 p z hz] with y hy
    simp only [hDd, hy, hΦ0, sub_self]
  have hD0 : ∀ z, D (0, z) = 0 := fun z => by simp only [hDd, hh0, hΦ0, sub_self]
  filter_upwards [clds_small D hDc hD0 K hK hoff k ε hε, clds_small D hDc hD0 K hK hoff 1 δ hδ] with p hp1 hp2
  set e' : ℂ → V 1 := fun z => Φ (h p z) (e z) with he'
  have he'cd : ContDiff ℝ ∞ e' := hΦ.comp ((hpc p).prodMk hecd)
  have he'd : Differentiable ℝ e' := he'cd.differentiable (by simp)
  have hdiff : (fun w => D (p, w)) = fun w => e' w - e w := rfl
  have hcl : ∀ z, ‖e' z - e z‖ ≤ δ ∧ ‖fderiv ℝ e' z - fderiv ℝ e z‖ ≤ δ := fun z => by
    have h0 := hp2 0 (by norm_num) z
    have h1 := hp2 1 le_rfl z
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one, hdiff, fderiv_fun_sub (he'd z) (hed z)] at h1
    exact ⟨h0, h1⟩
  have himm : ∀ z ∈ closedBall (0 : ℂ) r, Function.Injective (fderiv ℝ e' z) := fun z hz => by
    refine hstab₂ (mem_cthickening_of_dist_le _ (fderiv ℝ e z) _ _ (Set.mem_image_of_mem _ hz) ?_)
    rw [dist_eq_norm]; exact (hcl z).2.trans (min_le_right _ _)
  have hee : ∀ z ∉ K, e' =ᶠ[𝓝 z] e := fun z hz => by
    filter_upwards [hoff0 p z hz] with y hy
    simp only [he', hy, hΦ0]
  refine ⟨e', ⟨he'cd, hr, fun z hz => ?_, fun z hz => ?_⟩, fun hi => (hstab₁ hi e' he'd.differentiableOn fun z hz => ?_).mono ball_subset_closedBall, hee,
    hp1, fun z => ?_⟩
  · show H (Φ (h p z) (e z)) = 1
    rw [hΦH]; exact heS (hKρ (ball_subset_closedBall hz))
  · have hz' := ball_subset_closedBall hz
    exact himm z hz'
  · rw [(he'd z).fderivWithin (hu z hz), (hed z).fderivWithin (hu z hz)]
    exact ⟨(hcl z).1.trans (min_le_left _ _), (hcl z).2.trans (min_le_left _ _)⟩
  by_cases hzK : z ∈ K
  · have hform : ∀ w, liouville (e' z) (fderiv ℝ e' z w) =
        liouville (e z) (fderiv ℝ e z w) + fderiv ℝ (h p) z w := by
      intro w
      have hzρ := hKρ (ball_subset_closedBall (hKr hzK))
      have hxS := heS hzρ
      obtain ⟨hd1, hd2, hd3⟩ := hΦS (h p z) (e z) hxS
      have hR1 : liouville (e' z) (reeb H (e' z)) = 1 :=
        (reeb_spec H hH _ (by show H (Φ _ _) = 1; rw [hΦH]; exact hxS)).2.1
      have hform := FlowCalculus.fderiv_comp_time_space_apply Φ (h p) e z
        (hΦ.differentiable (by simp) _) ((hpc p).differentiable (by simp) z) (hed z) w
      rw [hd1.deriv, ← hd2, ← map_smul, ← map_add] at hform
      rw [show fderiv ℝ e' z w = _ from hform, map_add, map_smul, hd2, clds_liouville_add_smul,
        hd3 _ (hdH z hzρ w)]
      rw [show Φ (h p z) (e z) = e' z from rfl, hR1, mul_one, add_comm]
    apply Complex.ext
    · simp only [charField, dt, Complex.add_re, hform]
    · simp only [charField, ds, Complex.add_im, hform]; ring
  · have h1 := (hee z hzK).fderiv_eq (𝕜 := ℝ)
    have h2 := (hoff0 p z hzK).fderiv_eq (𝕜 := ℝ)
    have h3 := (hee z hzK).eq_of_nhds
    apply Complex.ext <;> simp [charField, dt, ds, h1, h2, h3]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem stab_c1 {e : ℂ → V 1} {ρ r : ℝ} (hecd : ContDiff ℝ ∞ e) (heD : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z)) (hr0 : 0 < r) (hrρ : r < ρ) :
    ∃ δ > 0, ∀ e' : ℂ → V 1, ContDiff ℝ ∞ e' → (∀ z, ‖e' z - e z‖ ≤ δ ∧ ‖fderiv ℝ e' z - fderiv ℝ e z‖ ≤ δ) →
      (∀ z ∈ closedBall (0 : ℂ) r, Function.Injective (fderiv ℝ e' z)) ∧ (InjOn e (ball 0 ρ) → InjOn e' (closedBall 0 r)) := by
  have hed : Differentiable ℝ e := hecd.differentiable (by simp)
  have hKρ : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℂ) r) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ hr0.ne']; exact nonempty_ball.2 hr0)
  obtain ⟨δ₁, hδ₁, hstab₁⟩ : ∃ δ > 0, Set.InjOn e (ball 0 ρ) → ∀ e' : ℂ → V 1, DifferentiableOn ℝ e' (closedBall (0 : ℂ) r) →
      (∀ z ∈ closedBall (0 : ℂ) r, ‖e' z - e z‖ ≤ δ ∧
        ‖fderivWithin ℝ e' (closedBall (0 : ℂ) r) z - fderivWithin ℝ e (closedBall (0 : ℂ) r) z‖ ≤ δ) →
      Set.InjOn e' (closedBall (0 : ℂ) r) := by
    by_cases hi : Set.InjOn e (ball 0 ρ)
    · obtain ⟨δ, hδ, h⟩ := exists_injOn_of_norm_fderivWithin_sub_le (closedBall (0 : ℂ) r)
        (isCompact_closedBall 0 r) (convex_closedBall _ _) hu e (hecd.of_le (by simp)).contDiffOn
        (hi.mono hKρ) (fun z hz => by
          rw [(hed z).fderivWithin (hu z hz)]; exact heD z (hKρ hz))
      exact ⟨δ, hδ, fun _ e' h1 h2 => (h e' h1 h2).1⟩
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
  have hfc : Continuous (fderiv ℝ e) := hecd.continuous_fderiv (by simp)
  obtain ⟨δ₂, hδ₂, hstab₂⟩ := ((isCompact_closedBall (0 : ℂ) r).image hfc).exists_cthickening_subset_open
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := ℂ) (F := V 1))
    (by rintro _ ⟨z, hz, rfl⟩; exact heD z (hKρ hz))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun e' he' hcl => ⟨fun z hz => ?_, fun hi => hstab₁ hi e' (he'.differentiable (by simp)).differentiableOn fun z hz => ?_⟩⟩
  · refine hstab₂ (mem_cthickening_of_dist_le _ (fderiv ℝ e z) _ _ (Set.mem_image_of_mem _ hz) ?_)
    rw [dist_eq_norm]; exact (hcl z).2.trans (min_le_right _ _)
  · rw [((he'.differentiable (by simp)) z).fderivWithin (hu z hz), (hed z).fderivWithin (hu z hz)]
    exact ⟨(hcl z).1.trans (min_le_left _ _), (hcl z).2.trans (min_le_left _ _)⟩

/-- Derivative of the radial projection at a point of the level. -/
private theorem pj_d {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1} (hx : H x = 1) (w : V 1) : ∃ c : ℝ, fderiv ℝ (proj H) x w = w + c • x := by
  have hx0 := cld_ne_zero hH hx
  have hexp : ∀ y : V 1, y ≠ 0 → proj H y = Real.exp (-2 * aCoord H y) • y := by
    intro y hy
    have h : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
    have h' : 0 < scaleToS H y := by unfold scaleToS; rw [dif_pos h]; exact (Classical.choose_spec h).1
    rw [proj, aCoord, show -2 * (-Real.log (scaleToS H y) / 2) = Real.log (scaleToS H y) by ring, Real.exp_log h']
  have hpx : proj H x = x := by simpa using proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos
  have h1 : Real.exp (-2 * aCoord H x) = 1 := by
    have h2 := hexp x hx0
    rw [hpx] at h2
    have h3 : (Real.exp (-2 * aCoord H x) - 1) • x = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    linarith [(smul_eq_zero.1 h3).resolve_right hx0]
  have h := contDiffAt_aCoord_proj H hH x hx0
  have d1 := (((h.1.differentiableAt (by simp)).hasFDerivAt.const_mul (-2)).exp).smul (hasFDerivAt_id x)
  have e1 : proj H =ᶠ[𝓝 x] fun y => Real.exp (-2 * aCoord H y) • id y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy using hexp y hy
  have d2 := d1.congr_of_eventuallyEq e1
  rw [d2.fderiv, h1]
  exact ⟨-(2 * fderiv ℝ (aCoord H) x w), by simp⟩

private noncomputable def jL : V 1 →L[ℝ] V 1 := LinearMap.toContinuousLinearMap
  { toFun := j0
    map_add' := fun a b => by funext k; simp only [j0, Pi.add_apply]; split_ifs <;> ring
    map_smul' := fun a b => by funext k; simp only [j0, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

/-- a vector in the contact plane transverse to a given direction -/
private noncomputable def mv (x u : V 1) : V 1 := dot x x • jL u - dot x u • jL x

private theorem mv_liou (x u : V 1) : liouville x (mv x u) = 0 := by
  have h : ∀ v : V 1, jL v = j0 v := fun v => rfl
  have d : ∀ a b : V 1, dot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := fun a b => by
    change (∑ k : Fin 4, (a : Fin 4 → ℝ) k * (b : Fin 4 → ℝ) k) = _; rw [Fin.sum_univ_four]
  simp only [liouville, cld_omega, mv, h, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [j0]; ring

private theorem mv_om (x u : V 1) : omega0 (mv x u) u = -((x 0 * u 1 - x 1 * u 0) ^ 2 + (x 0 * u 2 - x 2 * u 0) ^ 2 + (x 0 * u 3 - x 3 * u 0) ^ 2 +
    (x 1 * u 2 - x 2 * u 1) ^ 2 + (x 1 * u 3 - x 3 * u 1) ^ 2 + (x 2 * u 3 - x 3 * u 2) ^ 2) := by
  have h : ∀ v : V 1, jL v = j0 v := fun v => rfl
  have d : ∀ a b : V 1, dot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := fun a b => by
    change (∑ k : Fin 4, (a : Fin 4 → ℝ) k * (b : Fin 4 → ℝ) k) = _; rw [Fin.sum_univ_four]
  simp only [cld_omega, mv, h, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [j0]; ring

private theorem mv_neg {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x u : V 1} (hx : H x = 1) (hu : u ≠ 0) (hdu : fderiv ℝ H x u = 0) : omega0 (mv x u) u < 0 := by
  rw [mv_om, neg_lt_zero]
  by_contra hcon
  have hz : ∀ i j : Fin 4, (x : Fin 4 → ℝ) i * (u : Fin 4 → ℝ) j = (x : Fin 4 → ℝ) j * (u : Fin 4 → ℝ) i := by
    have key : ∀ a b c d e f : ℝ, ¬ 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
      intro a b c d e f h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · rw [← sq_eq_zero_iff]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
    obtain ⟨a, b, c, d, e, f⟩ := key _ _ _ _ _ _ hcon
    change (x : Fin 4 → ℝ) 0 * (u : Fin 4 → ℝ) 1 - (x : Fin 4 → ℝ) 1 * (u : Fin 4 → ℝ) 0 = 0 at a
    change (x : Fin 4 → ℝ) 0 * (u : Fin 4 → ℝ) 2 - (x : Fin 4 → ℝ) 2 * (u : Fin 4 → ℝ) 0 = 0 at b
    change (x : Fin 4 → ℝ) 0 * (u : Fin 4 → ℝ) 3 - (x : Fin 4 → ℝ) 3 * (u : Fin 4 → ℝ) 0 = 0 at c
    change (x : Fin 4 → ℝ) 1 * (u : Fin 4 → ℝ) 2 - (x : Fin 4 → ℝ) 2 * (u : Fin 4 → ℝ) 1 = 0 at d
    change (x : Fin 4 → ℝ) 1 * (u : Fin 4 → ℝ) 3 - (x : Fin 4 → ℝ) 3 * (u : Fin 4 → ℝ) 1 = 0 at e
    change (x : Fin 4 → ℝ) 2 * (u : Fin 4 → ℝ) 3 - (x : Fin 4 → ℝ) 3 * (u : Fin 4 → ℝ) 2 = 0 at f
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  refine hu (funext fun j => ?_)
  change (u : Fin 4 → ℝ) j = 0
  have h1 : (x : Fin 4 → ℝ) j • u = (u : Fin 4 → ℝ) j • x := by
    funext i
    have := hz j i
    change (x : Fin 4 → ℝ) j * (u : Fin 4 → ℝ) i = (u : Fin 4 → ℝ) j * (x : Fin 4 → ℝ) i
    rw [this]; ring
  have h2 := congrArg (fderiv ℝ H x) h1
  rw [map_smul, map_smul, hdu, smul_zero, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_right (hH.2.2 x hx).ne'

private theorem dot_smooth {f g : ℂ → V 1} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun z => dot (f z) (g z) := by
  unfold dot
  exact ContDiff.sum fun k _ => (contDiff_pi.1 hf k).mul (contDiff_pi.1 hg k)

private theorem cf_om (e : ℂ → V 1) (z v : ℂ) : om (charField e z) v = liouville (e z) (fderiv ℝ e z v) := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have h : ∀ a b : V 1, ∀ x y : ℝ, liouville (e z) (x • a + y • b) = x * liouville (e z) a + y * liouville (e z) b := fun a b x y => by
    rw [← cldL_apply, map_add, map_smul, map_smul]; rfl
  conv_rhs => rw [hv, map_add, map_smul, map_smul, h]
  simp only [om, charField, ds, dt]; ring

/-- A small rotation of the characteristic field near a compact set without zeros. -/
private theorem rot_im {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {e : ℂ → V 1} {t r : ℝ} (him : IsImmersedDisk H e t) (hr : 1 < r) (hrt : r < t)
    {C : Set ℂ} (hC : IsCompact C) (hCr : C ⊆ ball 0 r) (hX0 : ∀ z ∈ C, charField e z ≠ 0) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ ∀ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ → IsCompact (tsupport ζ) → tsupport ζ ⊆ ball 0 r → tsupport ζ ⊆ N → ∀ ε > 0,
      ∃ κ > 0, ∃ e₂ : ℂ → V 1, IsImmersedDisk H e₂ r ∧ (InjOn e (ball 0 t) → InjOn e₂ (ball 0 r)) ∧ (∀ z ∉ tsupport ζ, e₂ =ᶠ[𝓝 z] e) ∧
        (∀ z, ‖e₂ z - e z‖ ≤ ε) ∧ (∀ z, ‖charField e₂ z - charField e z‖ ≤ ε) ∧
        (∀ z ∈ C, ζ z = 0 → fderiv ℝ ζ z (charField e z) = 0 → charField e₂ z = charField e z ∧
          ∃ G > 0, dv (charField e₂) z = dv (charField e) z + κ * G * fderiv ℝ ζ z (Complex.I * charField e z)) ∧
        ∀ z, om (charField e₂ z) (charField e z) * ζ z ≤ 0 := by
  classical
  obtain ⟨hes, ht1, hmap, hdinj⟩ := id him
  have hr0 : 0 < r := by linarith
  have hrt' : ball (0 : ℂ) r ⊆ ball 0 t := ball_subset_ball hrt.le
  have hed : Differentiable ℝ e := hes.differentiable (by simp)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by simp)
  have hXs := contDiff_charField e hes
  set X := charField e with hX
  have hDe : ContDiff ℝ ∞ (fderiv ℝ e) := hes.fderiv_right (by simp)
  set u : ℂ → V 1 := fun z => fderiv ℝ e z (X z) with hu
  have hus : ContDiff ℝ ∞ u := hDe.clm_apply hXs
  set m : ℂ → V 1 := fun z => mv (e z) (u z) with hm
  have hms : ContDiff ℝ ∞ m := ((dot_smooth hes hes).smul (jL.contDiff.comp hus)).sub ((dot_smooth hes hus).smul (jL.contDiff.comp hes))
  have he1 : ∀ z ∈ ball (0 : ℂ) t, H (e z) = 1 := fun z hz => hmap hz
  have hdH : ∀ z ∈ ball (0 : ℂ) t, ∀ w, fderiv ℝ H (e z) (fderiv ℝ e z w) = 0 := by
    intro z hz w
    have hev : (H ∘ e) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hmap hy
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (hHd _) (hed z)] at h1
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1
  -- the thickening
  set base : ℂ × ℝ → V 1 := fun p => e p.1 + p.2 • m p.1 with hbase
  have hbs : ContDiff ℝ ∞ base := (hes.comp contDiff_fst).add (contDiff_snd.smul (hms.comp contDiff_fst))
  set P : ℂ × ℝ → V 1 := fun p => proj H (base p) with hP
  set U : Set (ℂ × ℝ) := {p | p.1 ∈ ball (0 : ℂ) t ∧ base p ≠ 0} with hUd
  have hU : IsOpen U := (isOpen_ball.preimage continuous_fst).inter (isOpen_ne.preimage hbs.continuous)
  have hPs : ContDiffOn ℝ ∞ P U := fun p hp => (((contDiffAt_aCoord_proj H hH _ hp.2).2).comp p hbs.contDiffAt).contDiffWithinAt
  have hb0 : ∀ z, base (z, 0) = e z := fun z => by simp [hbase]
  have hz0U : ∀ z ∈ ball (0 : ℂ) t, (z, (0 : ℝ)) ∈ U := fun z hz => ⟨hz, by rw [hb0]; exact cld_ne_zero hH (he1 z hz)⟩
  have hP0 : ∀ z ∈ ball (0 : ℂ) t, P (z, 0) = e z := fun z hz => by
    simp only [hP]; rw [hb0]; simpa using proj_smul_eq_of_mem_energySurface H hH (e z) (hmap hz) 1 one_pos
  have hPd : ∀ p ∈ U, HasFDerivAt P (fderiv ℝ P p) p := fun p hp => ((hPs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hPv : ∀ z ∈ ball (0 : ℂ) t, ∀ v, fderiv ℝ P (z, 0) (v, 0) = fderiv ℝ e z v := fun z hz v => by
    have hinc : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z := (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
    have h1 := (hPd _ (hz0U z hz)).comp z hinc
    have h2 : P ∘ (fun z : ℂ => (z, (0 : ℝ))) =ᶠ[𝓝 z] e := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hP0 w hw
    have h3 := h1.unique ((hed z).hasFDerivAt.congr_of_eventuallyEq h2)
    simpa using congrArg (fun L : ℂ →L[ℝ] V 1 => L v) h3
  have hPg : ∀ z ∈ ball (0 : ℂ) t, ∃ c : ℝ, fderiv ℝ P (z, 0) (0, 1) = m z + c • e z := fun z hz => by
    obtain ⟨c, hc⟩ := pj_d hH (he1 z hz) (m z)
    refine ⟨c, ?_⟩
    rw [← hc]
    have h1 : HasDerivAt (fun s : ℝ => ((z, s) : ℂ × ℝ)) (0, 1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := (hPd _ (hz0U z hz)).comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (fun s : ℝ => base (z, s)) (m z) 0 := by
      simpa [hbase] using ((hasDerivAt_id (0 : ℝ)).smul_const (m z)).const_add (e z)
    have h4 : HasFDerivAt (proj H) (fderiv ℝ (proj H) (e z)) (base (z, 0)) := by
      rw [hb0]; exact ((contDiffAt_aCoord_proj H hH _ (cld_ne_zero hH (he1 z hz))).2.differentiableAt (by simp)).hasFDerivAt
    exact h2.unique (h4.comp_hasDerivAt (0 : ℝ) h3)
  have hgl : ∀ z ∈ ball (0 : ℂ) t, liouville (e z) (fderiv ℝ P (z, 0) (0, 1)) = 0 := fun z hz => by
    obtain ⟨c, hc⟩ := hPg z hz
    have h1 : liouville (e z) (m z) = 0 := mv_liou _ _
    have h2 : liouville (e z) (e z) = 0 := by simp only [liouville, cld_omega]; ring
    rw [hc, ← cldL_apply, map_add, map_smul, cldL_apply, cldL_apply, h1, h2]; simp
  have hul : ∀ z, liouville (e z) (u z) = 0 := fun z => by rw [hu, ← cf_om, om_self]
  have hgo : ∀ z ∈ ball (0 : ℂ) t, X z ≠ 0 → omega0 (fderiv ℝ P (z, 0) (0, 1)) (u z) < 0 := fun z hz hne => by
    obtain ⟨c, hc⟩ := hPg z hz
    have h1 : u z ≠ 0 := fun h => hne (hdinj z hz (h.trans (map_zero _).symm))
    have h2 := mv_neg hH (he1 z hz) h1 (hdH z hz _)
    have h3 := hul z
    have h4 : omega0 (m z + c • e z) (u z) = omega0 (mv (e z) (u z)) (u z) + 2 * c * liouville (e z) (u z) := by
      simp only [hm, liouville, cld_omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hc, h4, h3]; linarith
  -- the pulled back form
  set α := cldα (fun _ => 1) P with hα
  have hαs : ContDiffOn ℝ ∞ α U := cldα_smooth contDiff_const hU hPs
  have hαa : ∀ p w, α p w = liouville (P p) (fderiv ℝ P p w) := fun p w => by rw [hα, cldα_apply, one_mul]
  have hαD : ∀ p ∈ U, ∀ a b, cldD α p a b = omega0 (fderiv ℝ P p a) (fderiv ℝ P p b) := fun p hp a b => by
    rw [hα, cldα_D contDiff_const hU hPs p hp]; simp
  have hαd : ∀ p ∈ U, HasFDerivAt α (fderiv ℝ α p) p := fun p hp => ((hαs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hsplit : ∀ (p : ℂ × ℝ) (v : ℂ) (a : ℝ), fderiv ℝ P p (v, a) = fderiv ℝ P p (v, 0) + a • fderiv ℝ P p (0, 1) := fun p v a => by
    rw [← map_smul, ← map_add]; simp
  have hf0 : ∀ z ∈ ball (0 : ℂ) t, ∀ η : ℝ, α (z, 0) (X z, η) = 0 := fun z hz η => by
    rw [hαa, hsplit, hP0 z hz, hPv z hz, ← cldL_apply, map_add, map_smul, cldL_apply, cldL_apply, hgl z hz]
    rw [show liouville (e z) (fderiv ℝ e z (X z)) = 0 from hul z]; simp
  have hdf : ∀ z ∈ ball (0 : ℂ) t, X z ≠ 0 → fderiv ℝ α (z, 0) (0, 1) (X z, 0) < 0 := fun z hz hne => by
    have h1 := hαD _ (hz0U z hz) (0, 1) (X z, 0)
    rw [hPv z hz] at h1
    have h2 : fderiv ℝ α (z, 0) (X z, 0) (0, 1) = 0 := by
      have hinc : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z := (ContinuousLinearMap.inl ℝ ℂ ℝ).hasFDerivAt
      have h3 := ((hαd _ (hz0U z hz)).comp z hinc).clm_apply (hasFDerivAt_const ((0, 1) : ℂ × ℝ) z)
      have h4 : (fun w : ℂ => α (w, 0) ((0, 1) : ℂ × ℝ)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [hαa, hP0 w hw]; exact hgl w hw
      have h5 := h3.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq h4)
      simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L (X z)) h5
    unfold cldD at h1
    rw [h2, sub_zero] at h1; rw [h1]; exact hgo z hz hne
  -- a uniform neighbourhood
  obtain ⟨N, hNo, hCN, η₀, hη₀, HN⟩ : ∃ N, IsOpen N ∧ C ⊆ N ∧ ∃ η₀ > 0, ∀ z ∈ N, ∀ d η : ℝ, |d| < η₀ → |η| < η₀ →
      (z, d) ∈ U ∧ fderiv ℝ α (z, d) (0, 1) (X z, η) < 0 := by
    set V' : Set (ℂ × (ℝ × ℝ)) := {p | (p.1, p.2.1) ∈ U} with hV'
    have hV'o : IsOpen V' := hU.preimage (by fun_prop)
    have hc : ContinuousOn (fun p : ℂ × (ℝ × ℝ) => fderiv ℝ α (p.1, p.2.1) (0, 1) (X p.1, p.2.2)) V' := by
      have h1 : ContinuousOn (fderiv ℝ α) U := (hαs.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
      have h2 : ContinuousOn (fun p : ℂ × (ℝ × ℝ) => fderiv ℝ α (p.1, p.2.1)) V' :=
        h1.comp (f := fun p : ℂ × (ℝ × ℝ) => (p.1, p.2.1)) (by fun_prop) fun p hp => hp
      have h3 : Continuous fun p : ℂ × (ℝ × ℝ) => ((X p.1, p.2.2) : ℂ × ℝ) := (hXs.continuous.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
      exact (h2.clm_apply continuousOn_const).clm_apply h3.continuousOn
    have hA := hc.isOpen_inter_preimage hV'o (isOpen_Iio (a := (0 : ℝ)))
    obtain ⟨N, T, h1, h2, h3, h4, h5⟩ := generalized_tube_lemma hC (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ)))) hA (by
      rintro ⟨z, d⟩ ⟨hz, hd⟩
      rw [mem_singleton_iff] at hd; subst hd
      exact ⟨hz0U z (hrt' (hCr hz)), hdf z (hrt' (hCr hz)) (hX0 z hz)⟩)
    obtain ⟨η₀, hη₀, h6⟩ := Metric.isOpen_iff.1 h2 _ (h4 rfl)
    refine ⟨N, h1, h3, η₀, hη₀, fun z hz d η hd hη => ?_⟩
    have h7 : ((d, η) : ℝ × ℝ) ∈ T := h6 (by rw [mem_ball, Prod.dist_eq]; simpa using ⟨hd, hη⟩)
    have h8 := h5 (show (z, (d, η)) ∈ N ×ˢ T from ⟨hz, h7⟩)
    exact ⟨h8.1, h8.2⟩
  have hsgn : ∀ z ∈ N, ∀ d η : ℝ, |d| < η₀ → |η| < η₀ → α (z, d) (X z, η) * d ≤ 0 := fun z hz d η hd hη => by
    have hzt : z ∈ ball (0 : ℂ) t := (HN z hz 0 0 (by simpa using hη₀) (by simpa using hη₀)).1.1
    have h1 : ∀ s ∈ Ioo (-η₀) η₀, HasDerivAt (fun s => α (z, s) (X z, η)) (fderiv ℝ α (z, s) (0, 1) (X z, η)) s := fun s hs => by
      have a1 : HasDerivAt (fun s : ℝ => ((z, s) : ℂ × ℝ)) (0, 1) s := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have a2 := (hαd _ (HN z hz s η (abs_lt.2 hs) hη).1).comp_hasDerivAt s a1
      have a3 := a2.clm_apply (hasDerivAt_const s ((X z, η) : ℂ × ℝ))
      simpa using a3
    have h2 : StrictAntiOn (fun s => α (z, s) (X z, η)) (Ioo (-η₀) η₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun s hs => (h1 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Ioo] at hs
      rw [(h1 s hs).deriv]; exact (HN z hz s η (abs_lt.2 hs) hη).2
    have h0 := hf0 z hzt η
    have m0 : (0 : ℝ) ∈ Ioo (-η₀) η₀ := ⟨by linarith, hη₀⟩
    rcases lt_trichotomy d 0 with h | h | h
    · have := h2 (abs_lt.1 hd) m0 h
      simp only [h0] at this; exact mul_nonpos_of_nonneg_of_nonpos this.le h.le
    · rw [h, mul_zero]
    · have := h2 m0 (abs_lt.1 hd) h
      simp only [h0] at this; exact mul_nonpos_of_nonpos_of_nonneg this.le h.le
  refine ⟨N, hNo, hCN, fun ζ hζ hζc hζr hζN ε hε => ?_⟩
  set K := tsupport ζ with hK
  obtain ⟨M₀, hM₀⟩ : ∃ M, ∀ z, |ζ z| ≤ M := by
    obtain ⟨M, hM⟩ := (show HasCompactSupport ζ from hζc).exists_bound_of_continuous hζ.continuous
    exact ⟨M, hM⟩
  set b := η₀ / (2 * (|M₀| + 1)) with hb
  have hb0' : 0 < b := by positivity
  have hbM : ∀ z, b * |ζ z| < η₀ := fun z => by
    have h1 : |ζ z| ≤ |M₀| + 1 := (hM₀ z).trans (by linarith [le_abs_self M₀])
    have h2 : b * (|M₀| + 1) = η₀ / 2 := by rw [hb]; field_simp
    have := mul_le_mul_of_nonneg_left h1 hb0'.le
    linarith
  set δ : ℝ → ℂ → ℝ := fun κ z => b * Real.sin κ * ζ z with hδ
  have hδb : ∀ κ z, |δ κ z| < η₀ := fun κ z => by
    simp only [hδ]; rw [abs_mul, abs_mul, abs_of_pos hb0']
    refine lt_of_le_of_lt ?_ (hbM z)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb0'.le (Real.abs_sin_le_one κ)) (abs_nonneg _)
  have hδ0 : ∀ κ, ∀ z ∉ K, δ κ z = 0 := fun κ z hz => by simp only [hδ]; rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hδU : ∀ κ, ∀ z ∈ K, (z, δ κ z) ∈ U := fun κ z hz => (HN z (hζN hz) _ 0 (hδb κ z) (by simpa using hη₀)).1
  set F : ℝ × ℂ → V 1 := fun q => if q.2 ∈ K then P (q.2, δ q.1 q.2) else e q.2 with hF
  have hδs : ContDiff ℝ ∞ fun q : ℝ × ℂ => δ q.1 q.2 :=
    (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul (hζ.comp contDiff_snd)
  have hFb : ∀ κ, ∀ z ∈ ball (0 : ℂ) t, F (κ, z) = P (z, δ κ z) := fun κ z hz => by
    by_cases h : z ∈ K
    · exact if_pos h
    · rw [hδ0 κ z h, hP0 z hz]; exact if_neg h
  have hFoff : ∀ κ, ∀ z ∉ K, F (κ, z) = e z := fun κ z hz => if_neg hz
  have hKo : IsOpen Kᶜ := hζc.isClosed.isOpen_compl
  have hUb : ∀ κ, ∀ z ∈ ball (0 : ℂ) t, (z, δ κ z) ∈ U := fun κ z hz => by
    by_cases h : z ∈ K
    · exact hδU κ z h
    · rw [hδ0 κ z h]; exact hz0U z hz
  have hFs : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨κ, z⟩
    by_cases h : z ∈ K
    · have h1 : F =ᶠ[𝓝 (κ, z)] fun q => P (q.2, δ q.1 q.2) := by
        filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds (show ((κ, z) : ℝ × ℂ) ∈ Prod.snd ⁻¹' ball (0 : ℂ) t from hrt' (hζr h))] with q hq
        exact hFb q.1 q.2 hq
      refine ContDiffAt.congr_of_eventuallyEq ?_ h1
      exact (hPs.contDiffAt (hU.mem_nhds (hδU κ z h))).comp (κ, z) (contDiff_snd.prodMk hδs).contDiffAt
    · have h1 : F =ᶠ[𝓝 (κ, z)] fun q => e q.2 := by
        filter_upwards [(hKo.preimage continuous_snd).mem_nhds (show ((κ, z) : ℝ × ℂ) ∈ Prod.snd ⁻¹' Kᶜ from h)] with q hq
        exact hFoff q.1 q.2 hq
      exact (hes.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq h1
  have hF0 : ∀ z, F (0, z) = e z := fun z => by
    by_cases h : z ∈ K
    · rw [hFb 0 z (hrt' (hζr h))]; simp only [hδ, Real.sin_zero, mul_zero, zero_mul]; exact hP0 z (hrt' (hζr h))
    · exact hFoff 0 z h
  have hFz : ∀ κ, ContDiff ℝ ∞ fun z => F (κ, z) := fun κ => hFs.comp (contDiff_const.prodMk contDiff_id)
  have hFe : ∀ κ, ∀ z ∉ K, (fun w => F (κ, w)) =ᶠ[𝓝 z] e := fun κ z hz => by
    filter_upwards [hKo.mem_nhds hz] with w hw using hFoff κ w hw
  -- smallness
  have hDs : ContDiff ℝ ∞ fun q : ℝ × ℂ => F q - e q.2 := hFs.sub (hes.comp contDiff_snd)
  have hFd : ∀ κ z v, fderiv ℝ (fun w => F (κ, w)) z v = fderiv ℝ F (κ, z) (0, v) := fun κ z v => by
    have h1 : HasFDerivAt (fun w : ℂ => ((κ, w) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z := hasFDerivAt_prodMk_right _ _
    have h2 := ((hFs.differentiable (by simp) (κ, z)).hasFDerivAt.comp z h1).fderiv
    have h3 : fderiv ℝ (fun w => F (κ, w)) z = _ := h2
    rw [h3]; simp
  have hEs : ContDiff ℝ ∞ fun q : ℝ × ℂ => charField (fun w => F (q.1, w)) q.2 - X q.2 := by
    refine ContDiff.sub ?_ (hXs.comp contDiff_snd)
    have h1 : ∀ v : ℂ, ContDiff ℝ ∞ fun q : ℝ × ℂ => cldL (F q) (fderiv ℝ F q (0, v)) := fun v =>
      (cldL.contDiff.comp hFs).clm_apply ((hFs.fderiv_right (by simp)).clm_apply contDiff_const)
    have h2 : (fun q : ℝ × ℂ => charField (fun w => F (q.1, w)) q.2) = fun q => (cldL (F q) (fderiv ℝ F q (0, Complex.I))) • (1 : ℂ) + (-(cldL (F q) (fderiv ℝ F q (0, 1)))) • Complex.I := by
      funext q; apply Complex.ext <;> simp [charField, dt, ds, hFd, cldL_apply]
    rw [h2]
    exact ((h1 _).smul contDiff_const).add ((h1 _).neg.smul contDiff_const)
  obtain ⟨δ₁, hδ₁, hst⟩ := stab_c1 hes hdinj hr0 hrt
  -- a bound for the derivative along the field
  obtain ⟨M₁, hM₁⟩ : ∃ M, ∀ z, |fderiv ℝ ζ z (X z)| ≤ M := by
    have h1 : HasCompactSupport fun z => fderiv ℝ ζ z (X z) := by
      refine HasCompactSupport.intro hζc fun z hz => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)]; rfl
    obtain ⟨M, hM⟩ := h1.exists_bound_of_continuous ((hζ.continuous_fderiv (by simp)).clm_apply hXs.continuous)
    exact ⟨M, hM⟩
  have hsin : ∀ᶠ κ in 𝓝 (0 : ℝ), |b * Real.sin κ| * (|M₁| + 1) < η₀ := by
    have : Continuous fun κ : ℝ => |b * Real.sin κ| * (|M₁| + 1) := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by simpa using hη₀))
  have hev : ∀ᶠ κ in 𝓝 (0 : ℝ), (∀ m ≤ 1, ∀ z, ‖iteratedFDeriv ℝ m (fun w => F (κ, w) - e w) z‖ ≤ min δ₁ ε) ∧
      (∀ m ≤ 0, ∀ z, ‖iteratedFDeriv ℝ m (fun w => charField (fun w => F (κ, w)) w - X w) z‖ ≤ ε) ∧ |b * Real.sin κ| * (|M₁| + 1) < η₀ :=
    (clds_small (fun q : ℝ × ℂ => F q - e q.2) hDs (fun z => by simp only [hF0, sub_self]) K hζc (fun κ z hz => by
      filter_upwards [hKo.mem_nhds hz] with w hw; simp only [hFoff κ w hw, sub_self]) 1 (min δ₁ ε) (lt_min hδ₁ hε)).and
    ((clds_small (fun q : ℝ × ℂ => charField (fun w => F (q.1, w)) q.2 - X q.2) hEs (fun z => by
        have : (fun w => F (0, w)) = e := funext hF0
        simp only [this, ← hX, sub_self]) K hζc (fun κ z hz => by
      filter_upwards [hKo.mem_nhds hz] with w hw
      have h1 := hFe κ w hw
      have h2 := h1.fderiv_eq (𝕜 := ℝ)
      rw [sub_eq_zero]
      simp only [hX, charField, dt, ds, h2, h1.eq_of_nhds]) 0 ε hε).and hsin)
  obtain ⟨κ₀, ⟨hs1, hs2, hs3⟩, hκ₀⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT Real.pi_pos)).exists (f := 𝓝[>] (0 : ℝ))
  set κ := b * Real.sin κ₀ with hκ
  have hκ0 : 0 < κ := mul_pos hb0' (Real.sin_pos_of_pos_of_lt_pi hκ₀.1 hκ₀.2)
  set e₂ : ℂ → V 1 := fun z => F (κ₀, z) with he₂
  have hcl : ∀ z, ‖e₂ z - e z‖ ≤ min δ₁ ε ∧ ‖fderiv ℝ e₂ z - fderiv ℝ e z‖ ≤ min δ₁ ε := fun z => by
    have h0 := hs1 0 (by norm_num) z
    have h1 := hs1 1 le_rfl z
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_one, fderiv_fun_sub ((hFz κ₀).differentiable (by simp) z) (hed z)] at h1
    exact ⟨h0, h1⟩
  obtain ⟨hi1, hi2⟩ := hst e₂ (hFz κ₀) fun z => ⟨(hcl z).1.trans (min_le_left _ _), (hcl z).2.trans (min_le_left _ _)⟩
  have he₂d : ∀ z ∈ ball (0 : ℂ) t, ∀ v, fderiv ℝ e₂ z v = fderiv ℝ P (z, κ * ζ z) (v, κ * fderiv ℝ ζ z v) := fun z hz v => by
    have h1 : e₂ =ᶠ[𝓝 z] fun w => P (w, κ * ζ w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hFb κ₀ w hw
    have h2 : HasFDerivAt (fun w : ℂ => ((w, κ * ζ w) : ℂ × ℝ)) ((ContinuousLinearMap.id ℝ ℂ).prod (κ • fderiv ℝ ζ z)) z :=
      (hasFDerivAt_id z).prodMk ((hζ.differentiable (by simp) z).hasFDerivAt.const_mul κ)
    have h3 := (hPd (z, κ * ζ z) (hUb κ₀ z hz)).comp z h2
    have h4 : fderiv ℝ (fun w => P (w, κ * ζ w)) z = _ := h3.fderiv
    rw [h1.fderiv_eq, h4]; simp
  refine ⟨κ, hκ0, e₂, ⟨hFz κ₀, hr, fun z hz => ?_, fun z hz => hi1 z (ball_subset_closedBall hz)⟩, fun hi => (hi2 hi).mono ball_subset_closedBall, hFe κ₀,
    fun z => (hcl z).1.trans (min_le_right _ _), fun z => ?_, fun z hz hz0 hzX => ?_, fun z => ?_⟩
  · rw [show e₂ z = P (z, δ κ₀ z) from hFb κ₀ z (hrt' hz)]
    exact proj_mem_energySurface H hH _ (hUb κ₀ z (hrt' hz)).2
  · have := hs2 0 le_rfl z; rwa [norm_iteratedFDeriv_zero] at this
  · have hzt := hrt' (hCr hz)
    have h0 : e₂ z = e z := by rw [show e₂ z = P (z, κ * ζ z) from hFb κ₀ z hzt, hz0, mul_zero]; exact hP0 z hzt
    set g := fderiv ℝ P (z, 0) (0, 1) with hg
    have h1 : ∀ v, fderiv ℝ e₂ z v = fderiv ℝ e z v + (κ * fderiv ℝ ζ z v) • g := fun v => by
      rw [he₂d z hzt, hz0, mul_zero, hsplit, hPv z hzt]
    have h2 : ∀ v, liouville (e₂ z) (fderiv ℝ e₂ z v) = liouville (e z) (fderiv ℝ e z v) := fun v => by
      rw [h0, h1, ← cldL_apply, map_add, map_smul, cldL_apply, cldL_apply, hgl z hzt, smul_zero, add_zero]
    refine ⟨by apply Complex.ext <;> simp [hX, charField, dt, ds, h2], ?_⟩
    have hn : 0 < Complex.normSq (X z) := Complex.normSq_pos.2 (hX0 z hz)
    have hgu := hgo z hzt (hX0 z hz)
    refine ⟨-(omega0 g (u z)) / Complex.normSq (X z), div_pos (by linarith) hn, ?_⟩
    unfold dv
    rw [charField_div_eq_omega0 e₂ (hFz κ₀), charField_div_eq_omega0 e hes]
    simp only [ds, dt, h1]
    set A := fderiv ℝ e z 1
    set B := fderiv ℝ e z Complex.I
    set a := fderiv ℝ ζ z 1
    set b' := fderiv ℝ ζ z Complex.I
    have hdec : ∀ v : ℂ, v = v.re • (1 : ℂ) + v.im • Complex.I := fun v => by apply Complex.ext <;> simp
    have k1 : ∀ v : ℂ, fderiv ℝ ζ z v = v.re * a + v.im * b' := fun v => by
      conv_lhs => rw [hdec v, map_add, map_smul, map_smul]
      rfl
    have k2 : u z = (X z).re • A + (X z).im • B := by
      change fderiv ℝ e z (X z) = _
      conv_lhs => rw [hdec (X z), map_add, map_smul, map_smul]
    have k3 : omega0 g (u z) = (X z).re * omega0 g A + (X z).im * omega0 g B := by
      rw [k2]; simp only [cld_omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have k4 : omega0 (A + (κ * a) • g) (B + (κ * b') • g) = omega0 A B + κ * (a * omega0 g B - b' * omega0 g A) := by
      simp only [cld_omega, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [k1] at hzX
    rw [k4, k3, k1, Complex.normSq_apply]
    rw [Complex.normSq_apply] at hn
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    generalize omega0 g A = p at *
    generalize omega0 g B = q at *
    generalize (X z).re = x at *
    generalize (X z).im = y at *
    have k5 : a * q - b' * p = -(x * p + y * q) / (x * x + y * y) * ((0 * x - 1 * y) * a + (0 * y + 1 * x) * b') := by
      rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
      linear_combination (q * x - p * y) * hzX
    linear_combination κ * k5
  · by_cases h : z ∈ K
    · have hzt := hrt' (hζr h)
      have h1 : om (charField e₂ z) (X z) = α (z, κ * ζ z) (X z, κ * fderiv ℝ ζ z (X z)) := by
        rw [cf_om, hαa, he₂d z hzt]; congr 1; exact hFb κ₀ z hzt
      have h2 := hsgn z (hζN h) (κ * ζ z) (κ * fderiv ℝ ζ z (X z)) (hδb κ₀ z) (by
        rw [abs_mul]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hM₁ z).trans (by linarith [le_abs_self M₁])) (abs_nonneg _)) hs3)
      rw [← h1] at h2
      have h3 : om (charField e₂ z) (X z) * (κ * ζ z) = κ * (om (charField e₂ z) (X z) * ζ z) := by ring
      rw [h3] at h2
      by_contra h4
      exact absurd (mul_pos hκ0 (not_le.1 h4)) (not_lt.2 h2)
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem ri_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (C : Set ℂ) (hC : IsCompact C) (hCr : C ⊆ ball 0 r) (hC0 : ∀ z ∈ C, charField e z ≠ 0) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ ∀ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ → IsCompact (tsupport ζ) → tsupport ζ ⊆ ball 0 r → tsupport ζ ⊆ N → ∀ ε > 0,
      ∃ κ > 0, ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ (∀ z ∉ tsupport ζ, e' =ᶠ[𝓝 z] e) ∧
        (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z, ‖charField e' z - charField e z‖ ≤ ε) ∧
        (∀ z ∈ C, ζ z = 0 → fderiv ℝ ζ z (charField e z) = 0 → charField e' z = charField e z ∧
          ∃ G > 0, (fderiv ℝ (charField e') z 1).re + (fderiv ℝ (charField e') z Complex.I).im =
            (fderiv ℝ (charField e) z 1).re + (fderiv ℝ (charField e) z Complex.I).im +
              κ * G * fderiv ℝ ζ z (Complex.I * charField e z)) ∧
        ∀ z, ((charField e' z).re * (charField e z).im - (charField e' z).im * (charField e z).re) * ζ z ≤ 0 :=
  rot_im hH he hr hrρ hC hCr hC0

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (C : Set ℂ) (hC : IsCompact C) (hCr : C ⊆ ball 0 r) (hC0 : ∀ z ∈ C, charField e z ≠ 0) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ ∀ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ → IsCompact (tsupport ζ) → tsupport ζ ⊆ ball 0 r → tsupport ζ ⊆ N → ∀ ε > 0,
      ∃ κ > 0, ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ (∀ z ∉ tsupport ζ, e' =ᶠ[𝓝 z] e) ∧
        (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z, ‖charField e' z - charField e z‖ ≤ ε) ∧
        (∀ z ∈ C, ζ z = 0 → fderiv ℝ ζ z (charField e z) = 0 → charField e' z = charField e z ∧
          ∃ G > 0, (fderiv ℝ (charField e') z 1).re + (fderiv ℝ (charField e') z Complex.I).im =
            (fderiv ℝ (charField e) z 1).re + (fderiv ℝ (charField e) z Complex.I).im +
              κ * G * fderiv ℝ ζ z (Complex.I * charField e z)) ∧
        ∀ z, ((charField e' z).re * (charField e z).im - (charField e' z).im * (charField e z).re) * ζ z ≤ 0 :=
  ri_aux H hH e ρ r he hr hrρ C hC hCr hC0

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Rotating the characteristic field near a compact set. Let `e` immerse the disk of radius `ρ` into a strictly star-shaped level, `1 < r < ρ`, and `C` a compact subset of the
ball of radius `r` without zeros of `charField e`. For cut-off functions `ζ` with support near `C` and `ε > 0` there are `κ > 0` and an immersed disk `e'` of radius `r`,
`ε`-close to `e`, equal to `e` off the support of `ζ`, and injective if `e` is, whose characteristic field is `ε`-close to that of `e` and rotated from it in the direction
given by the sign of `ζ`. At points of `C` with `ζ = 0` and `dζ(V) = 0` the field `V` is unchanged and its divergence changes by `κ G dζ(i V)`, `G > 0`. -/
theorem exists_immersedDisk_rotate_charField (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (C : Set ℂ) (hC : IsCompact C) (hCr : C ⊆ ball 0 r) (hC0 : ∀ z ∈ C, charField e z ≠ 0) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ ∀ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ → IsCompact (tsupport ζ) → tsupport ζ ⊆ ball 0 r → tsupport ζ ⊆ N → ∀ ε > 0,
      ∃ κ > 0, ∃ e' : ℂ → V 1, IsImmersedDisk H e' r ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r)) ∧ (∀ z ∉ tsupport ζ, e' =ᶠ[𝓝 z] e) ∧
        (∀ z, ‖e' z - e z‖ ≤ ε) ∧ (∀ z, ‖charField e' z - charField e z‖ ≤ ε) ∧
        (∀ z ∈ C, ζ z = 0 → fderiv ℝ ζ z (charField e z) = 0 → charField e' z = charField e z ∧
          ∃ G > 0, (fderiv ℝ (charField e') z 1).re + (fderiv ℝ (charField e') z Complex.I).im =
            (fderiv ℝ (charField e) z 1).re + (fderiv ℝ (charField e) z Complex.I).im +
              κ * G * fderiv ℝ ζ z (Complex.I * charField e z)) ∧
        ∀ z, ((charField e' z).re * (charField e z).im - (charField e' z).im * (charField e z).re) * ζ z ≤ 0 := by
  first
  | exact _root_.solution H hH e ρ r he hr hrρ C hC hCr hC0
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
