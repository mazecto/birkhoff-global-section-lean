import Definitions.Def_FiniteEnergyPlane_DiskFoliation
import Mathlib
import Theorems.Thm_FlowCalculus_exists_smooth_flow_of_compact_support
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Theorems.Thm_TeschlODE_Planar_generalized_poincare_bendixson
import Theorems.Thm_FiniteEnergyPlane_exists_integralCurve_tendsto_atBot_of_sublevel
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_fderiv_eq_smul_id
import Theorems.Thm_FiniteEnergyPlane_exists_local_separatrices
import Theorems.Thm_FiniteEnergyPlane_exists_homeomorph_linear_flow_of_saddle
import Theorems.Thm_FiniteEnergyPlane_closedOrbit_attracts_or_repels_inside
import Theorems.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.Thm_FiniteEnergyPlane_charField_div_eq_omega0
import Theorems.Thm_FiniteEnergyPlane_omega0_ds_dt_ne_zero_of_charField_eq_zero_of_isImmersedDisk
import Theorems.Thm_FiniteEnergyPlane_exists_immersedDisk_smul_charField_add
import Theorems.Thm_FiniteEnergyPlane_eventually_exists_immersedDisk_charField_add
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_cancel_zeros
import Theorems.Thm_FiniteEnergyPlane_lt_of_le_of_hasDerivWithinAt_pos_at_level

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

private theorem CF.of {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) {Φ : ℝ → ℂ → ℂ} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) : CF X Φ := by
  obtain ⟨Ψ, G⟩ := CF.exists hX hXc
  have : Φ = Ψ := by
    funext t x
    have := G.uniq (σ := fun s => Φ s x) (fun s => hΦ s x) t
    simp only [hΦ0] at this; exact this
  rw [this]; exact G

private theorem CF.J_det {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) (t : ℝ) (x : ℂ) : F.J t x = LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) := by
  rw [cldh_det]; simp only [CF.J, om]; ring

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

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- An open connected set in the plane minus a point is connected. -/
private theorem conn_diff_singleton {A : Set ℂ} (hA : IsPreconnected A) (hAo : IsOpen A) (z : ℂ) : IsPreconnected (A \ {z}) := by
  by_cases hz : z ∈ A
  swap
  · rwa [diff_singleton_eq_self hz]
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hAo z hz
  -- the punctured ball
  have hpb : IsPreconnected (ball z r \ {z}) := by
    have h1 : ball z r \ {z} = (fun q : ℝ × ℝ => z + q.1 * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
      ext w; constructor
      · rintro ⟨hw, hwz⟩
        have hne : w - z ≠ 0 := sub_ne_zero.2 hwz
        refine ⟨(‖w - z‖, Complex.arg (w - z)), ⟨⟨norm_pos_iff.2 hne, by simpa [dist_eq_norm] using hw⟩, trivial⟩, ?_⟩
        simp only [Complex.norm_mul_exp_arg_mul_I]; ring
      · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
        have h2 : ‖(s : ℂ) * Complex.exp (t * Complex.I)‖ = s := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, h2]; exact hs.2, fun h => ?_⟩
        have h3 : (s : ℂ) * Complex.exp (t * Complex.I) = 0 := by simpa using h
        rw [h3, norm_zero] at h2
        exact hs.1.ne h2
    rw [h1]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  rw [isPreconnected_iff_subset_of_disjoint]
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → A \ {z} ⊆ u ∪ v → (A \ {z}) ∩ (u ∩ v) = ∅ → ball z r \ {z} ⊆ u → A \ {z} ⊆ u ∨ A \ {z} ⊆ v := by
    intro u v hu hv hsub hd hb
    have hBA : ball z r \ {z} ⊆ A \ {z} := diff_subset_diff_left hrA
    have h1 := (isPreconnected_iff_subset_of_disjoint.1 hA) (u ∪ ball z r) (v ∩ (A \ {z})) (hu.union isOpen_ball)
      (hv.inter (hAo.sdiff isClosed_singleton)) (fun x hx => by
        by_cases h : x = z
        · rw [h]; exact Or.inl (Or.inr (mem_ball_self hr))
        · rcases hsub ⟨hx, h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨h', hx, h⟩) (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨-, h1 | h1, h2, h3⟩
        · exact (eq_empty_iff_forall_notMem.1 hd) x ⟨h3, h1, h2⟩
        · exact (eq_empty_iff_forall_notMem.1 hd) x ⟨h3, hb ⟨h1, h3.2⟩, h2⟩)
    rcases h1 with h1 | h1
    · left
      rintro x hx
      rcases h1 hx.1 with h2 | h2
      · exact h2
      · exact hb ⟨h2, hx.2⟩
    · exact absurd (h1 hz).2.2 (by simp)
  intro u v hu hv hsub hd
  have hd' : (ball z r \ {z}) ∩ (u ∩ v) = ∅ := subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ (diff_subset_diff_left hrA))
  rcases (isPreconnected_iff_subset_of_disjoint.1 hpb) u v hu hv ((diff_subset_diff_left hrA).trans hsub) hd' with h | h
  · exact key u v hu hv hsub hd h
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm

private theorem conn_diff_finite {A : Set ℂ} (hA : IsPreconnected A) (hAo : IsOpen A) {Z : Set ℂ} (hZ : Z.Finite) : IsPreconnected (A \ Z) := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => simpa
  | @insert z Z _ hZ ih =>
    rw [← union_singleton, ← diff_diff]
    exact conn_diff_singleton ih (hAo.sdiff hZ.isClosed) z

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The inside `Ω` of a closed orbit through `p`: no closed orbits in it, good zeros, and the closed orbit attracts from the inside. -/
private structure Stp (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (C Ω O : Set ℂ) : Prop where
  I : Ins C Ω O
  per : ∀ y ∈ C, CPer X Φ y
  inv : ∀ t, ∀ x ∈ C, Φ t x ∈ C
  G : Good X Φ (closure Ω)
  no : ∀ x ∈ Ω, ¬ CPer X Φ x
  A : Att X Φ C Ω

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem basin_open (F : CF X Φ) {l : Filter ℂ} {V : Set ℂ} (hV : IsOpen V) (hVl : V ∈ l) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩi : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω)
    (h : ∀ x ∈ V ∩ Ω, Tendsto (fun t => Φ t x) atTop l) : IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop l} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxt⟩
  obtain ⟨t, ht⟩ := (hxt.eventually hVl).exists
  filter_upwards [hΩ.mem_nhds hx, (F.cx t).continuousAt.eventually (hV.mem_nhds ht)] with y hy hyt
  refine ⟨hy, ?_⟩
  have := F.tendsto_shift (h _ ⟨hyt, hΩi t y hy⟩) (-t)
  simpa only [F.back] using this

private theorem hΩi (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω := F.in_inv h.I h.inv

private theorem hzΩ {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : ∀ z ∈ closure Ω, X z = 0 → z ∈ Ω := fun z hz h0 => by
  rw [h.I.cl] at hz
  exact hz.resolve_right fun hc => (h.per z hc).1 h0

/-- forward limits -/
private theorem hfw (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {x : ℂ} (hx : x ∈ Ω) :
    (∃ z ∈ Ω, X z = 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z)) ∨ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C) := by
  rcases F.lim h.I.cpt (F.inv_closure (F.hΩi h)) h.G.fin h.G.no (subset_closure hx) with ⟨z, hz, hz0, h1⟩ | ⟨y, hy, hyp, hcl⟩
  · exact Or.inl ⟨z, hzΩ h z hz hz0, hz0, h1⟩
  · right
    rw [h.I.cl] at hy
    have hyC : y ∈ C := hy.resolve_left fun h1 => h.no y h1 hyp
    obtain ⟨V, hVo, hVs, hV⟩ := h.A.attr
    have h1 : MapClusterPt y atTop fun t => Φ t x := by
      have : y ∈ F.orb y := F.mem_orb y
      rw [← hcl] at this; exact this
    obtain ⟨t, ht⟩ := (h1.frequently (hVo.mem_nhds (hVs hyC))).exists
    have := F.tendsto_shift (hV _ ⟨ht, F.hΩi h t x hx⟩) (-t)
    simpa only [F.back] using this

/-- backward limits -/
private theorem hbw (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {x : ℂ} (hx : x ∈ Ω) :
    ∃ z ∈ Ω, X z = 0 ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z) := by
  rcases F.neg.lim h.I.cpt (fun t => F.inv_closure (F.hΩi h) (-t)) h.G.neg.fin h.G.neg.no (subset_closure hx) with ⟨z, hz, hz0, h1⟩ | ⟨y, hy, hyp, hcl⟩
  · have hz0' : X z = 0 := by simpa using hz0
    exact ⟨z, hzΩ h z hz hz0', hz0', h1⟩
  · exfalso
    have hyp' : CPer X Φ y := by
      obtain ⟨h1, T, hT, h2⟩ := hyp
      refine ⟨by simpa using h1, T, hT, ?_⟩
      have := F.forth T y
      simp only at h2
      rwa [h2] at this
    rw [h.I.cl] at hy
    have hyC : y ∈ C := hy.resolve_left fun h1 => h.no y h1 hyp'
    have h1 : y ∈ F.neg.orb y := F.neg.mem_orb y
    rw [← hcl] at h1
    exact h.A.rep x hx y hyC h1

private theorem hsnkne (F : CF X Φ) {x z : ℂ} (hz : Snk X Φ z) (h : Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)) : x = z :=
  F.neg.src_of_cluster (Src.neg.2 hz) h.mapClusterPt

private theorem hsrcne (F : CF X Φ) {x z : ℂ} (hz : Src X Φ z) (h : Tendsto (fun t => Φ t x) atTop (𝓝 z)) : x = z :=
  F.src_of_cluster hz h.mapClusterPt

private theorem _root_.FiniteEnergyPlane.Src.z {z : ℂ} (h : Src X Φ z) : X z = 0 := by have := h.zero; simpa using this

private theorem not_snk_src (F : CF X Φ) {z : ℂ} (hs : Snk X Φ z) (h : Src X Φ z) : False := by
  obtain ⟨x, hx⟩ := ((hs.attr.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] z, _).exists
  exact hx.2 (F.hsrcne h hx.1)

private theorem basC_open (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C)} := by
  obtain ⟨V, hVo, hVs, hV⟩ := h.A.attr
  exact F.basin_open hVo (hVo.mem_nhdsSet.2 hVs) h.I.o (F.hΩi h) hV

private theorem basS_open (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {z : ℂ} (hz : Snk X Φ z) :
    IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝 z)} := by
  obtain ⟨V, hVz, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hz.attr
  exact F.basin_open hVo (hVo.mem_nhds hzV) h.I.o (F.hΩi h) fun x hx => hVz hx.1

private theorem basR_open (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {z : ℂ} (hz : Src X Φ z) :
    IsOpen {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)} := by
  obtain ⟨V, hVz, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hz.attr
  exact F.neg.basin_open hVo (hVo.mem_nhds hzV) h.I.o (fun t => F.hΩi h (-t)) fun x hx => hVz hx.1

private theorem hsep {C Ω O : Set ℂ} (h : Ins C Ω O) (hC : IsCompact C) {l : Filter ℝ} [l.NeBot] {f : ℝ → ℂ} {z : ℂ} (hz : z ∈ Ω) (h1 : Tendsto f l (𝓝 z)) :
    ¬ Tendsto f l (𝓝ˢ C) := by
  intro h2
  have hd : Disjoint (𝓝 z) (𝓝ˢ C) := by
    rw [← nhdsSet_singleton]
    exact SeparatedNhds.disjoint_nhdsSet (SeparatedNhds.of_isCompact_isCompact isCompact_singleton hC
      (disjoint_singleton_left.2 (disjoint_left.1 h.disjC hz)))
  exact (h1.not_tendsto hd) h2

private theorem _root_.FiniteEnergyPlane.Stp.cptC {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) : IsCompact C :=
  h.I.cpt.of_isClosed_subset (by rw [← h.I.fr]; exact isClosed_frontier) (by rw [h.I.cl]; exact subset_union_right)

/-- some regular point of `Ω` tends to the closed orbit -/
private theorem ex_basC (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hne : C.Nonempty) : ∃ x ∈ Ω, X x ≠ 0 ∧ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C) := by
  obtain ⟨V, hVo, hVs, hV⟩ := h.A.attr
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hxV, hxΩ⟩ : (V ∩ Ω).Nonempty :=
    mem_closure_iff.1 (show p ∈ closure Ω by rw [h.I.cl]; exact Or.inr hp) V hVo (hVs hp)
  refine ⟨x, hxΩ, fun h0 => ?_, hV x ⟨hxV, hxΩ⟩⟩
  exact hsep (l := atTop) h.I h.cptC hxΩ (by simp only [F.fix h0]; exact tendsto_const_nhds) (hV x ⟨hxV, hxΩ⟩)

/-- If there are neither sinks nor saddles, there is one zero, and it is a source. -/
private theorem one_src (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hall : ∀ z ∈ Ω, X z = 0 → Src X Φ z) :
    ∃ z₀ ∈ Ω, Src X Φ z₀ ∧ ∀ z ∈ Ω, X z = 0 → z = z₀ := by
  obtain ⟨x, hx⟩ := h.I.c.nonempty
  obtain ⟨z₀, hz₀, hz₀0, hx₀⟩ := F.hbw h hx
  refine ⟨z₀, hz₀, hall z₀ hz₀ hz₀0, fun z hz h0 => ?_⟩
  have := h.I.c.isPreconnected.subset_left_of_subset_union (F.basR_open h (hall z₀ hz₀ hz₀0))
    (isOpen_biUnion (s := {z | z ∈ Ω ∧ X z = 0 ∧ z ≠ z₀}) fun z hz => F.basR_open h (hall z hz.1 hz.2.1)) (by
      rw [disjoint_left]
      rintro y ⟨-, h1⟩ h2
      rw [mem_iUnion₂] at h2
      obtain ⟨w, hw, -, h3⟩ := h2
      exact hw.2.2 (tendsto_nhds_unique h3 h1)) (fun y hy => by
      obtain ⟨w, hw, hw0, hwt⟩ := F.hbw h hy
      by_cases h : w = z₀
      · exact Or.inl ⟨hy, h ▸ hwt⟩
      · exact Or.inr (mem_biUnion (show w ∈ {z | z ∈ Ω ∧ X z = 0 ∧ z ≠ z₀} from ⟨hw, hw0, h⟩) ⟨hy, hwt⟩)) ⟨x, hx, hx, hx₀⟩
  refine tendsto_nhds_unique ?_ (this hz).2
  simp only [F.fix h0]; exact tendsto_const_nhds

/-- An orbit that tends to a saddle comes from a source. -/
private theorem src_sad (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {q y : ℂ} (hq : q ∈ Ω) (hq0 : X q = 0) (hq1 : ¬ Snk X Φ q) (hq2 : ¬ Src X Φ q)
    (hy : y ∈ Ω) (hy0 : X y ≠ 0) (hyt : Tendsto (fun t => Φ t y) atTop (𝓝 q)) : ∃ a ∈ Ω, Src X Φ a ∧ Conn X Φ y a q := by
  obtain ⟨a, ha, ha0, hat⟩ := F.hbw h hy
  refine ⟨a, ha, ?_, hy0, hat, hyt⟩
  by_contra hns
  refine h.G.no y (subset_closure hy) a (subset_closure ha) q (subset_closure hq) ha0 hq0 (fun h1 => hy0 ?_) hns hq1 hq2 ⟨hy0, hat, hyt⟩
  rw [F.hsnkne h1 hat]; exact ha0

/-- An orbit that comes from a saddle tends to a sink or to the closed orbit. -/
private theorem sad_snk (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {q y : ℂ} (hq : q ∈ Ω) (hq0 : X q = 0) (hq1 : ¬ Snk X Φ q) (hq2 : ¬ Src X Φ q)
    (hy : y ∈ Ω) (hy0 : X y ≠ 0) (hyt : Tendsto (fun t => Φ (-t) y) atTop (𝓝 q)) :
    (∃ b ∈ Ω, Snk X Φ b ∧ Conn X Φ y q b) ∨ Tendsto (fun t => Φ t y) atTop (𝓝ˢ C) := by
  rcases F.hfw h hy with ⟨b, hbΩ, hb0, hbt⟩ | h1
  · left
    refine ⟨b, hbΩ, ?_, hy0, hyt, hbt⟩
    by_contra hns
    refine h.G.no y (subset_closure hy) q (subset_closure hq) b (subset_closure hbΩ) hq0 hb0 hq1 hq2 hns (fun h1 => hy0 ?_) ⟨hy0, hyt, hbt⟩
    rw [F.hsrcne h1 hbt]; exact hb0
  · exact Or.inr h1

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- A chart in which the flow near `q` is the linear saddle flow. -/
private structure Chart (Φ : ℝ → ℂ → ℂ) (q : ℂ) (ψ : ℝ × ℝ ≃ₜ ℂ) (l m r : ℝ) : Prop where
  l0 : 0 < l
  m0 : 0 < m
  r0 : 0 < r
  c : ψ (0, 0) = q
  key : ∀ x y t : ℝ, (∀ s ∈ uIcc 0 t, |Real.exp (l * s) * x| < r ∧ |Real.exp (-m * s) * y| < r) →
    Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y)

namespace Chart

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ}

/-- forward motion in the box -/
private theorem fwd (h : Chart Φ q ψ l m r) {x y t : ℝ} (ht : 0 ≤ t) (hx : |Real.exp (l * t) * x| < r) (hy : |y| < r) :
    Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y) := by
  refine h.key x y t fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [abs_mul, Real.abs_exp] at hx ⊢
  rw [abs_mul, Real.abs_exp]
  constructor
  · refine lt_of_le_of_lt ?_ hx
    gcongr
    · exact h.l0.le
    · exact hs.2
  · refine lt_of_le_of_lt ?_ hy
    refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg h.m0.le hs.1; linarith

private theorem stab (h : Chart Φ q ψ l m r) {y : ℝ} (hy : |y| < r) : Tendsto (fun t => Φ t (ψ (0, y))) atTop (𝓝 q) := by
  have h1 : Tendsto (fun t => ψ ((0 : ℝ), Real.exp (-m * t) * y)) atTop (𝓝 q) := by
    rw [← h.c]
    refine (ψ.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ?_)
    have h2 : Tendsto (fun t : ℝ => Real.exp (-m * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [h.m0]))
    simpa using h2.mul_const y
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.fwd ht (by simpa using h.r0) hy, mul_zero]

/-- the chart for the reversed flow -/
private theorem neg (h : Chart Φ q ψ l m r) : Chart (fun t => Φ (-t)) q ((Homeomorph.prodComm ℝ ℝ).trans ψ) m l r where
  l0 := h.m0
  m0 := h.l0
  r0 := h.r0
  c := h.c
  key x y t H := by
    have := h.key y x (-t) fun s hs => by
      have h1 := H (-s) (by
        rw [mem_uIcc] at hs ⊢
        rcases hs with hs | hs
        · right; constructor <;> linarith [hs.1, hs.2]
        · left; constructor <;> linarith [hs.1, hs.2])
      rw [show -l * -s = l * s by ring, show m * -s = -m * s by ring] at h1
      exact h1.symm
    rw [show -m * -t = m * t by ring, show l * -t = -l * t by ring] at this
    exact this

private theorem unst (h : Chart Φ q ψ l m r) {x : ℝ} (hx : |x| < r) : Tendsto (fun t => Φ (-t) (ψ (x, 0))) atTop (𝓝 q) := h.neg.stab hx

/-- An orbit that stays in the box in the future is on the stable branch. -/
private theorem on_stab (h : Chart Φ q ψ l m r) (F : CF X Φ) {z : ℂ} (hz : Tendsto (fun t => Φ t z) atTop (𝓝 q)) :
    ∀ᶠ t in atTop, ∃ y, |y| < r / 2 ∧ Φ t z = ψ (0, y) := by
  have hr2 : 0 < r / 2 := half_pos h.r0
  have hU : ψ '' (ball 0 (r / 2) ×ˢ ball 0 (r / 2)) ∈ 𝓝 q := by
    rw [← h.c]
    exact ψ.isOpenMap.image_mem_nhds (prod_mem_nhds (ball_mem_nhds _ hr2) (ball_mem_nhds _ hr2))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hz.eventually hU)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩ := ht₀ t ht
  simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
  have hx0 : x = 0 := by
    by_contra hne
    have hxp : 0 < |x| := abs_pos.2 hne
    -- the time at which the first coordinate has modulus `r / 2`
    set s := Real.log (r / 2 / |x|) / l with hs
    have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hxp]; linarith)) h.l0.le
    have hsx : |Real.exp (l * s) * x| = r / 2 := by
      rw [abs_mul, Real.abs_exp, hs, mul_div_cancel₀ _ h.l0.ne', Real.exp_log (by positivity), div_mul_cancel₀ _ hxp.ne']
    have h1 := h.fwd hs0 (by rw [hsx]; linarith [h.r0]) (by linarith : |y| < r)
    rw [he, F.add] at h1
    obtain ⟨⟨x', y'⟩, ⟨hx', -⟩, he'⟩ := ht₀ (s + t) (by linarith)
    rw [h1] at he'
    have h2 : x' = Real.exp (l * s) * x := congrArg Prod.fst (ψ.injective he')
    simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx'
    rw [h2, hsx] at hx'
    exact lt_irrefl _ hx'
  exact ⟨y, hy, by rw [← he, hx0]⟩

/-- Passage: near a point of the stable branch, an orbit either is on the stable branch or passes near one of the two unstable branches. -/
private theorem pass (h : Chart Φ q ψ l m r) (F : CF X Φ) {B : Set ℂ} (hB : IsOpen B) (hBi : ∀ t, ∀ x ∈ B, Φ t x ∈ B)
    (h1 : ψ (r / 2, 0) ∈ B) (h2 : ψ (-(r / 2), 0) ∈ B) {Q : ℂ} (hQ : Tendsto (fun t => Φ t Q) atTop (𝓝 q)) :
    ∀ᶠ z in 𝓝 Q, z ∈ B ∨ Tendsto (fun t => Φ t z) atTop (𝓝 q) := by
  have hr2 : 0 < r / 2 := half_pos h.r0
  have hη : ∀ᶠ y in 𝓝 (0 : ℝ), ψ (r / 2, y) ∈ B ∧ ψ (-(r / 2), y) ∈ B :=
    ((ψ.continuous.comp (Continuous.prodMk_right (r / 2))).continuousAt.eventually (hB.mem_nhds h1)).and
      ((ψ.continuous.comp (Continuous.prodMk_right (-(r / 2)))).continuousAt.eventually (hB.mem_nhds h2))
  obtain ⟨η, hη0, hη⟩ := Metric.eventually_nhds_iff.1 hη
  obtain ⟨t₀, y₀, hy₀, he⟩ := (h.on_stab F hQ).exists
  -- after the time `T` the second coordinate is small
  obtain ⟨T, hT0, hT⟩ : ∃ T ≥ 0, ∀ t ≥ T, Real.exp (-m * t) * (r / 2) < η := by
    have h3 : Tendsto (fun t : ℝ => Real.exp (-m * t) * (r / 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => Real.exp (-m * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [h.m0]))
      simpa using h2.mul_const (r / 2)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hη0))
    exact ⟨max T 0, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  have hU : ψ '' (ball 0 (r / 2 * Real.exp (-(l * T))) ×ˢ ball 0 (r / 2)) ∈ 𝓝 (Φ t₀ Q) := by
    rw [he]
    exact ψ.isOpenMap.image_mem_nhds (prod_mem_nhds (ball_mem_nhds _ (by positivity)) (isOpen_ball.mem_nhds (by simpa using hy₀)))
  filter_upwards [(F.cx t₀).continuousAt.eventually hU] with z hz
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := hz
  simp only [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx hy
  by_cases hx0 : x = 0
  · right
    subst hx0
    have := F.tendsto_shift (h.stab (by linarith : |y| < r)) (-t₀)
    rwa [hxy, F.back] at this
  · left
    have hxp : 0 < |x| := abs_pos.2 hx0
    set s := Real.log (r / 2 / |x|) / l with hs
    have hsx : |Real.exp (l * s) * x| = r / 2 := by
      rw [abs_mul, Real.abs_exp, hs, mul_div_cancel₀ _ h.l0.ne', Real.exp_log (by positivity), div_mul_cancel₀ _ hxp.ne']
    have hsT : T ≤ s := by
      rw [hs, le_div_iff₀ h.l0, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hxp]
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at hx
      rw [mul_comm T l]; linarith
    have h3 := h.fwd (hT0.trans hsT) (by rw [hsx]; linarith) (by linarith : |y| < r)
    have h4 : |Real.exp (-m * s) * y| < η := by
      rw [abs_mul, Real.abs_exp]
      refine lt_of_le_of_lt ?_ (hT s hsT)
      gcongr
    have h5 := hη (y := Real.exp (-m * s) * y) (by rw [Real.dist_eq, sub_zero]; exact h4)
    have h6 : Φ s (ψ (x, y)) ∈ B := by
      rw [h3]
      rcases (abs_eq hr2.le).1 hsx with h7 | h7
      · rw [h7]; exact h5.1
      · rw [h7]; exact h5.2
    rw [hxy, F.add] at h6
    exact (F.mem_iff hBi).1 h6

end Chart

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem lim_mem (F : CF X Φ) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩi : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω) {q x : ℂ} (hq : q ∈ Ω) {σ : ℝ → ℝ}
    (h : Tendsto (fun t => Φ (σ t) x) atTop (𝓝 q)) : x ∈ Ω := by
  obtain ⟨t, ht⟩ := (h.eventually (hΩ.mem_nhds hq)).exists
  exact (F.mem_iff hΩi).1 ht

private theorem reg_of_lim (F : CF X Φ) {q x : ℂ} (hne : x ≠ q) {σ : ℝ → ℝ} (h : Tendsto (fun t => Φ (σ t) x) atTop (𝓝 q)) : X x ≠ 0 := fun h0 => by
  simp only [F.fix h0] at h
  exact hne (tendsto_nhds_unique tendsto_const_nhds h)

/-- If there is a sink, some saddle is joined to it. -/
private theorem sink_conn (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hne : C.Nonempty)
    (hch : ∀ q ∈ Ω, X q = 0 → ¬ Snk X Φ q → ¬ Src X Φ q → ∃ ψ l m r, Chart Φ q ψ l m r) {b : ℂ} (hb : b ∈ Ω) (hbs : Snk X Φ b) :
    ∃ q ∈ Ω, X q = 0 ∧ ¬ Snk X Φ q ∧ ¬ Src X Φ q ∧ ∃ y ∈ Ω, Conn X Φ y q b := by
  set U := {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝 b)} with hU
  have hUo : IsOpen U := F.basS_open h hbs
  have hZf : {z | z ∈ Ω ∧ X z = 0}.Finite := h.G.fin.subset fun z hz => ⟨subset_closure hz.1, hz.2⟩
  have hconn := conn_diff_finite h.I.c.isPreconnected h.I.o hZf
  -- a regular point in the frontier of the basin
  obtain ⟨Q, hQΩ, hQ0, hQU, hQc⟩ : ∃ Q ∈ Ω, X Q ≠ 0 ∧ Q ∉ U ∧ Q ∈ closure U := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₁, hx₁Ω, hx₁0, hx₁⟩ := F.ex_basC h hne
    have h1 : ((Ω \ {z | z ∈ Ω ∧ X z = 0}) ∩ U).Nonempty := by
      have hbU : b ∈ U := ⟨hb, by simp only [F.fix hbs.zero]; exact tendsto_const_nhds⟩
      have hev : ∀ᶠ x in 𝓝 b, x ∈ U := hUo.mem_nhds hbU
      obtain ⟨x, hx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] b, _).exists
      exact ⟨x, ⟨hx.1.1, fun h0 => F.reg_of_lim hx.2 (σ := fun t => t) hx.1.2 h0.2⟩, hx.1⟩
    have h2 := hconn.subset_left_of_subset_union hUo (v := (closure U)ᶜ) isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) (fun x hx => by
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · exact Or.inr (hcon x hx.1 (fun h0 => hx.2 ⟨hx.1, h0⟩) hxU)) h1
    exact hsep h.I h.cptC hb (h2 ⟨hx₁Ω, fun h0 => hx₁0 h0.2⟩).2 hx₁
  -- it tends to a saddle
  have hfr : ∃ᶠ z in 𝓝 Q, z ∈ U := mem_closure_iff_frequently.1 hQc
  obtain ⟨q, hq, hq0, hqt⟩ := (F.hfw h hQΩ).resolve_right fun h1 => by
    obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually ((F.basC_open h).mem_nhds ⟨hQΩ, h1⟩)).exists
    exact hsep h.I h.cptC hb hz.2 hz'.2
  have hq1 : ¬ Snk X Φ q := fun hs => by
    obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually ((F.basS_open h hs).mem_nhds ⟨hQΩ, hqt⟩)).exists
    have := tendsto_nhds_unique hz.2 hz'.2
    exact hQU ⟨hQΩ, this ▸ hqt⟩
  have hq2 : ¬ Src X Φ q := fun hs => hQ0 (by rw [F.hsrcne hs hqt]; exact hq0)
  refine ⟨q, hq, hq0, hq1, hq2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, l, m, r, hψ⟩ := hch q hq hq0 hq1 hq2
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  -- the union of the other basins
  let B := {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝ˢ C)} ∪
    ⋃ b' ∈ {b' | Snk X Φ b' ∧ b' ∈ Ω ∧ b' ≠ b}, {x | x ∈ Ω ∧ Tendsto (fun t => Φ t x) atTop (𝓝 b')}
  have hBo : IsOpen B := (F.basC_open h).union (isOpen_biUnion fun b' hb' => F.basS_open h hb'.1)
  have hBi : ∀ t, ∀ x ∈ B, Φ t x ∈ B := by
    rintro t x (hx | hx)
    · exact Or.inl ⟨F.hΩi h t x hx.1, F.tendsto_shift hx.2 t⟩
    · rw [mem_iUnion₂] at hx
      obtain ⟨b', hb', hx⟩ := hx
      exact Or.inr (mem_biUnion hb' ⟨F.hΩi h t x hx.1, F.tendsto_shift hx.2 t⟩)
  have hun : ∀ x, x ≠ 0 → |x| < r → ψ (x, 0) ∈ B := by
    intro x hx0 hx
    have h1 := hψ.unst hx
    have hne' : ψ (x, 0) ≠ q := fun he => hx0 (by
      rw [← hψ.c] at he; exact congrArg Prod.fst (ψ.injective he))
    have h2 := F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => -t) h1
    have h3 := F.reg_of_lim hne' (σ := fun t => -t) h1
    rcases F.sad_snk h hq hq0 hq1 hq2 h2 h3 h1 with ⟨b', hb', hb's, hc⟩ | h4
    · refine Or.inr (mem_biUnion (show b' ∈ {b' | Snk X Φ b' ∧ b' ∈ Ω ∧ b' ≠ b} from ⟨hb's, hb', fun he => ?_⟩) ⟨h2, hc.2.2⟩)
      exact hcon _ h2 (he ▸ hc)
    · exact Or.inl ⟨h2, h4⟩
  have hp := hψ.pass F hBo hBi (hun _ hr2.ne' (by rw [abs_of_pos hr2]; linarith)) (hun _ (by linarith) (by rw [abs_neg, abs_of_pos hr2]; linarith)) hqt
  obtain ⟨z, hz, hz'⟩ := (hfr.and_eventually hp).exists
  rcases hz' with (hz' | hz') | hz'
  · exact hsep h.I h.cptC hb hz.2 hz'.2
  · rw [mem_iUnion₂] at hz'
    obtain ⟨b', hb', hz'⟩ := hz'
    exact hb'.2.2 (tendsto_nhds_unique hz'.2 hz.2)
  · exact hq1 (tendsto_nhds_unique hz' hz.2 ▸ hbs)

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem CF.J_det' {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) (t : ℝ) (x : ℂ) : LinearMap.det (fderiv ℝ (Φ t) x : ℂ →ₗ[ℝ] ℂ) = F.J t x := by
  rw [cldh_det]; simp only [CF.J, om]; ring

private theorem CF.saddle_chart {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ)
    {q : ℂ} (hq : X q = 0) (hdet : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ (ψ : ℝ × ℝ ≃ₜ ℂ) (l m r : ℝ), 0 < l ∧ 0 < m ∧ 0 < r ∧ ψ (0, 0) = q ∧
      ∀ x y t : ℝ, (∀ s ∈ uIcc 0 t, |Real.exp (l * s) * x| < r ∧ |Real.exp (-m * s) * y| < r) →
        Φ t (ψ (x, y)) = ψ (Real.exp (l * t) * x, Real.exp (-m * t) * y) :=
  exists_homeomorph_linear_flow_of_saddle X F.Xs F.sup Φ F.zero F.d q hq hdet

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem CF.dich {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) (hno : ∀ x ∈ Ω, ¬ CPer X Φ x) :
    ∃ T > 0, Φ T p = p ∧ ((Att X Φ (F.orb p) Ω ∧ F.J T p ≤ 1) ∨
      (Att (fun z => -X z) (fun t => Φ (-t)) (F.orb p) Ω ∧ 1 ≤ F.J T p)) := by
  obtain ⟨h0, T₀, hT₀, h1⟩ := hp
  obtain ⟨T, hT, hTp, h⟩ := closedOrbit_attracts_or_repels_inside X F.Xs F.sup Φ F.zero F.d p h0 T₀ hT₀ h1 Ω hI.o hI.c hI.b hI.fr
    fun x hx h2 T hT h3 => hno x hx ⟨h2, T, hT, h3⟩
  rw [F.J_det'] at h
  refine ⟨T, hT, hTp, ?_⟩
  rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨⟨a, b, c⟩, d⟩
  · exact Or.inr ⟨⟨a, by simp only [neg_neg]; exact b, c⟩, d⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem trace_eq_dv (X : ℂ → ℂ) (z : ℂ) : LinearMap.trace ℝ ℂ (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) = dv X z := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, dv]

/-- a zero with positive trace and determinant -/
private def PSrc (X : ℂ → ℂ) (z : ℂ) : Prop := X z = 0 ∧ 0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < dv X z

/-- a saddle with negative trace -/
private def NSad (X : ℂ → ℂ) (z : ℂ) : Prop := X z = 0 ∧ LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ dv X z < 0

private theorem Chart.not_snk {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (h : Chart Φ q ψ l m r) (F : CF X Φ) : ¬ Snk X Φ q := fun hs => by
  have h1 := h.unst (x := r / 2) (by rw [abs_of_pos (half_pos h.r0)]; linarith [h.r0])
  have h2 := F.hsnkne hs h1
  rw [← h.c] at h2
  exact (half_pos h.r0).ne' (congrArg Prod.fst (ψ.injective h2))

private theorem Chart.not_src {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (h : Chart Φ q ψ l m r) (F : CF X Φ) : ¬ Src X Φ q := fun hs => by
  have h1 := h.stab (y := r / 2) (by rw [abs_of_pos (half_pos h.r0)]; linarith [h.r0])
  have h2 := F.hsrcne hs h1
  rw [← h.c] at h2
  exact (half_pos h.r0).ne' (congrArg Prod.snd (ψ.injective h2))

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem chart_ex (F : CF X Φ) {q : ℂ} (hq : X q = 0) (hdet : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) : ∃ ψ l m r, Chart Φ q ψ l m r := by
  obtain ⟨ψ, l, m, r, h1, h2, h3, h4, h5⟩ := F.saddle_chart hq hdet
  exact ⟨ψ, l, m, r, h1, h2, h3, h4, h5⟩

private theorem J_pow (F : CF X Φ) {p : ℂ} {T : ℝ} (h : Φ T p = p) (n : ℕ) : F.J (n * T) p = F.J T p ^ n := by
  induction n with
  | zero => simp [F.J_zero]
  | succ n ih =>
    have h1 := F.J_add (n * T) T p
    rw [h, ih] at h1
    rw [pow_succ, ← h1]; congr 1; push_cast; ring

/-- A contracting closed orbit without closed orbits inside attracts from inside. -/
private theorem att_of_J (F : CF X Φ) {p : ℂ} (hp : CPer X Φ p) {Ω O : Set ℂ} (hI : Ins (F.orb p) Ω O) (hno : ∀ x ∈ Ω, ¬ CPer X Φ x)
    {T : ℝ} (hT : 0 < T) (hTp : Φ T p = p) (hJ' : F.J T p < 1) : Att X Φ (F.orb p) Ω := by
  obtain ⟨T₂, hT₂, hT₂p, hA⟩ := F.dich hp hI hno
  rcases hA with h1 | h1
  · exact h1.1
  · exfalso
    obtain ⟨T₀, hT₀, h2, h3⟩ := F.min_per hp
    have h4 : ∀ T > 0, Φ T p = p → ∃ n : ℕ, F.J T p = F.J T₀ p ^ n ∧ n ≠ 0 := fun T hT hTp => by
      obtain ⟨n, hn⟩ := h3 T 0 (by rw [hTp, F.zero])
      rw [zero_add] at hn
      have hn0 : 0 < n := by
        by_contra hcon
        have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hcon
        have := mul_nonpos_of_nonpos_of_nonneg this hT₀.le
        linarith
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
      refine ⟨k, ?_, by rintro rfl; simp at hn0⟩
      rw [← F.J_pow h2, hn]; simp
    obtain ⟨n, h5, h5'⟩ := h4 T hT hTp
    obtain ⟨m, h6, h6'⟩ := h4 T₂ hT₂ hT₂p
    have h7 : F.J T₀ p < 1 := by
      by_contra hcon
      have := one_le_pow₀ (not_lt.1 hcon) (n := n)
      linarith
    have h8 := pow_lt_one₀ (F.J_pos T₀ p).le h7 h6'
    linarith [h1.2]

/-- the kinds of nondegenerate zeros -/
private theorem cls (F : CF X Φ) {z : ℂ} (hz : X z = 0) (hd : LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) (hv : dv X z ≠ 0) :
    ((0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ dv X z < 0 ∧ Snk X Φ z) ∨ (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < dv X z ∧ Src X Φ z) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ ¬ Snk X Φ z ∧ ¬ Src X Φ z)) ∧ Iso X Φ z := by
  rcases lt_or_gt_of_ne hd with h | h
  · obtain ⟨ψ, l, m, r, hc⟩ := F.chart_ex hz h
    exact ⟨Or.inr (Or.inr ⟨h, hc.not_snk F, hc.not_src F⟩), F.sad_iso hz h⟩
  · rcases lt_or_gt_of_ne hv with h' | h'
    · have := snk_of_det F hz (by rw [trace_eq_dv]; exact h') h
      exact ⟨Or.inl ⟨h, h', this⟩, F.snk_iso this⟩
    · have := src_of_det F hz (by rw [trace_eq_dv]; exact h') h
      exact ⟨Or.inr (Or.inl ⟨h, h', this⟩), F.src_iso this⟩

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem inj_of_det {A : ℂ →L[ℝ] ℂ} (hd : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0) : Function.Injective A :=
  LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)))

private theorem zero_fin {X : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) {U : Set ℂ} (hUc : IsCompact (closure U))
    (hfr : ∀ z ∈ closure U, X z = 0 → z ∈ U) (hnd : ∀ z ∈ U, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0) : {z | z ∈ U ∧ X z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hUc fun z hz => subset_closure hz.1
  have hx0 : X x = 0 := by
    have h1 : x ∈ closure {z | X z = 0} := closure_mono (fun z hz => hz.2) hacc.clusterPt.mem_closure
    exact ((isClosed_singleton (x := (0 : ℂ))).preimage hX.continuous).closure_subset h1
  have hd := inj_of_det (hnd x (hfr x hx hx0) hx0)
  have h2 : ∀ᶠ w in 𝓝[≠] x, X w ≠ X x := by
    obtain ⟨C, hC⟩ := (LinearMap.exists_antilipschitzWith (fderiv ℝ X x : ℂ →ₗ[ℝ] ℂ) (LinearMap.ker_eq_bot.2 hd))
    exact (hX.differentiable (by simp) x).hasFDerivAt.eventually_ne ⟨C, hC.2⟩
  rw [accPt_iff_frequently] at hacc
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨w, ⟨h3, h4⟩, h5⟩ := (hacc.and_eventually h2).exists
  exact h5 h3 (h4.2.trans hx0.symm)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- Zeros and connections in the inside of a closed orbit. -/
private theorem CF.good_of {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {Ω : Set ℂ} (ho : IsOpen Ω) (hi : ∀ t, ∀ x ∈ Ω, Φ t x ∈ Ω)
    (hzΩ : ∀ z ∈ closure Ω, X z = 0 → z ∈ Ω) (hfin : {z | z ∈ Ω ∧ X z = 0}.Finite)
    (hnd : ∀ z ∈ Ω, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0)
    (hno : ∀ y ∈ Ω, X y ≠ 0 → ∀ a ∈ Ω, ∀ b ∈ Ω, X a = 0 → LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → X b = 0 →
      LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 → ¬ (Tendsto (fun t => Φ t y) atBot (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b))) :
    Good X Φ (closure Ω) := by
  refine ⟨hfin.subset fun z hz => ⟨hzΩ z hz.1 hz.2, hz.2⟩, fun z hz h0 => (F.cls h0 (hnd z (hzΩ z hz h0) h0).1 (hnd z (hzΩ z hz h0) h0).2).2, ?_⟩
  intro y hy a ha b hb ha0 hb0 ha1 ha2 hb1 hb2 ⟨hy0, hya, hyb⟩
  have haΩ := hzΩ a ha ha0
  have hbΩ := hzΩ b hb hb0
  have hyΩ : y ∈ Ω := F.lim_mem ho hi hbΩ (σ := fun t => t) hyb
  have hsad : ∀ z ∈ Ω, X z = 0 → ¬ Snk X Φ z → ¬ Src X Φ z → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 := fun z hz h0 h1 h2 => by
    rcases (F.cls h0 (hnd z hz h0).1 (hnd z hz h0).2).1 with h4 | h4 | h4
    · exact absurd h4.2.2 h1
    · exact absurd h4.2.2 h2
    · exact h4.1
  refine hno y hyΩ hy0 a haΩ b hbΩ ha0 (hsad a haΩ ha0 ha1 ha2) hb0 (hsad b hbΩ hb0 hb1 hb2) ⟨?_, hyb⟩
  refine (hya.comp tendsto_neg_atBot_atTop).congr fun t => ?_
  simp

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

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem loc_inv {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {q : ℝ × ℝ} (hi : Function.Injective (fderiv ℝ f q)) :
    ∃ G : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ G (f q) ∧ G (f q) = q ∧ ∀ᶠ z in 𝓝 (f q), f (G z) = z := by
  have hsurj : Function.Surjective (fderiv ℝ f q : (ℝ × ℝ) →ₗ[ℝ] ℂ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Complex.finrank_real_complex])).1 hi
  let e := (LinearEquiv.ofBijective (fderiv ℝ f q : (ℝ × ℝ) →ₗ[ℝ] ℂ) ⟨hi, hsurj⟩).toContinuousLinearEquiv
  have hee : (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ f q := ContinuousLinearMap.ext fun _ => rfl
  have he : HasFDerivAt f (e : (ℝ × ℝ) →L[ℝ] ℂ) q := by
    rw [hee]; exact (hf.differentiable (by simp) q).hasFDerivAt
  let φ := hf.contDiffAt.toOpenPartialHomeomorph f he (by simp)
  have hmem : q ∈ φ.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
  have ht : f q ∈ φ.target := φ.map_source hmem
  refine ⟨φ.symm, hf.contDiffAt.to_localInverse he (by simp), φ.left_inv hmem, ?_⟩
  filter_upwards [φ.open_target.mem_nhds ht] with w hw using φ.right_inv hw

/-- A smooth path in the unit circle has a smooth angle. -/
private theorem circ_lift {g : ℝ → ℂ} {α β : ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo α β)) (hn : ∀ y ∈ Ioo α β, ‖g y‖ = 1) :
    ∃ ϑ : ℝ → ℝ, ContDiffOn ℝ ∞ ϑ (Ioo α β) ∧ ∀ y ∈ Ioo α β, g y = Complex.exp ((2 * Real.pi * ϑ y : ℝ) * Complex.I) := by
  rcases le_or_gt β α with h | h
  · exact ⟨0, contDiffOn_const, fun y hy => by linarith [hy.1, hy.2]⟩
  set y₀ := (α + β) / 2 with hy₀
  have hy₀' : y₀ ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have ho : IsOpen (Ioo α β) := isOpen_Ioo
  have hd : ContDiffOn ℝ ∞ (deriv g) (Ioo α β) := ((contDiffOn_infty_iff_deriv_of_isOpen ho).1 hg).2
  have hgd : ∀ y ∈ Ioo α β, HasDerivAt g (deriv g y) y := fun y hy => ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  -- the rate of the angle
  set j : ℝ → ℝ := fun y => (deriv g y * (starRingEnd ℂ) (g y)).im with hj
  have hjs : ContDiffOn ℝ ∞ j (Ioo α β) := by
    exact Complex.imCLM.contDiff.comp_contDiffOn (hd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hg))
  have hjc : ∀ y ∈ Ioo α β, IntervalIntegrable j volume y₀ y := fun y hy =>
    (hjs.continuousOn.mono ((convex_Ioo α β).ordConnected.uIcc_subset hy₀' hy)).intervalIntegrable
  set A : ℝ → ℝ := fun y => ∫ s in y₀..y, j s with hA
  have hAd : ∀ y ∈ Ioo α β, HasDerivAt A (j y) y := fun y hy => by
    refine intervalIntegral.integral_hasDerivAt_right (hjc y hy) ?_ (hjs.continuousOn.continuousAt (ho.mem_nhds hy))
    exact hjs.continuousOn.stronglyMeasurableAtFilter ho y hy
  have hAs : ContDiffOn ℝ ∞ A (Ioo α β) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen ho]
    refine ⟨fun y hy => (hAd y hy).differentiableAt.differentiableWithinAt, hjs.congr fun y hy => (hAd y hy).deriv⟩
  -- `g' = i j g`
  have hgj : ∀ y ∈ Ioo α β, deriv g y = (j y : ℂ) * Complex.I * g y := fun y hy => by
    have h1 : HasDerivAt (fun y => Complex.normSq (g y)) (2 * (deriv g y * (starRingEnd ℂ) (g y)).re) y := by
      have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hgd y hy)
      have i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hgd y hy)
      have := (r.mul r).add (i.mul i)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [Complex.normSq_apply])
      simp; ring
    have h2 : HasDerivAt (fun y => Complex.normSq (g y)) 0 y := by
      refine (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hy] with z hz
      rw [Complex.normSq_eq_norm_sq, hn z hz, one_pow]
    have h3 := h1.unique h2
    have h4 : deriv g y * (starRingEnd ℂ) (g y) = (j y : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [show (deriv g y * (starRingEnd ℂ) (g y)).re = 0 by linarith]; simp
      · simp [hj]
    have h5 : (starRingEnd ℂ) (g y) * g y = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn y hy]; simp
    calc deriv g y = deriv g y * ((starRingEnd ℂ) (g y) * g y) := by rw [h5, mul_one]
      _ = _ := by rw [← mul_assoc, h4]
  have hconst : ∀ y ∈ Ioo α β, g y * Complex.exp (-((A y : ℂ) * Complex.I)) = g y₀ := fun y hy => by
    have hB : ∀ z ∈ Ioo α β, HasDerivAt (fun y => g y * Complex.exp (-((A y : ℂ) * Complex.I))) 0 z := fun z hz => by
      have h1 := (((hAd z hz).ofReal_comp.mul_const Complex.I).neg).cexp
      refine ((hgd z hz).mul h1).congr_deriv ?_
      rw [hgj z hz]; ring
    have := ho.is_const_of_deriv_eq_zero (convex_Ioo α β).isPreconnected (fun z hz => (hB z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hB z hz).deriv) hy hy₀'
    rw [this]; simp [hA]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, g y₀ = Complex.exp (t₀ * Complex.I) := ⟨Complex.arg (g y₀), by
    have := Complex.norm_mul_exp_arg_mul_I (g y₀); rw [hn y₀ hy₀', Complex.ofReal_one, one_mul] at this; exact this.symm⟩
  refine ⟨fun y => (t₀ + A y) / (2 * Real.pi), (contDiffOn_const.add hAs).div_const _, fun y hy => ?_⟩
  have h1 : 2 * Real.pi * ((t₀ + A y) / (2 * Real.pi)) = t₀ + A y := by field_simp
  rw [h1, Complex.ofReal_add, add_mul, Complex.exp_add, ← ht₀, ← hconst y hy, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- A closed transversal around a source. -/
private structure Cir (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (a : ℂ) (c₀ : ℝ → ℂ) (D : Set ℂ) : Prop where
  s : ContDiff ℝ ∞ c₀
  per : ∀ t, c₀ (t + 1) = c₀ t
  inj : ∀ s t, c₀ s = c₀ t → ∃ n : ℤ, s = t + n
  o : IsOpen D
  cl : closure D = D ∪ range c₀
  dj : Disjoint D (range c₀)
  b : Bornology.IsBounded D
  mem : a ∈ D
  z : X a = 0
  tr : ∀ θ, 0 < om (X (c₀ θ)) (deriv c₀ θ)
  neg : ∀ θ, ∀ t < 0, Φ t (c₀ θ) ∈ D
  pos : ∀ θ, ∀ t > 0, Φ t (c₀ θ) ∉ closure D
  bk : ∀ x ∈ D, Tendsto (fun t => Φ (-t) x) atTop (𝓝 a)
  ex : ∀ x ∈ D, x ≠ a → ∃ t > 0, Φ t x ∈ range c₀
  lift : ∀ (g : ℝ → ℂ) (α β : ℝ), ContDiffOn ℝ ∞ g (Ioo α β) → (∀ y ∈ Ioo α β, g y ∈ range c₀) →
    ∃ ϑ : ℝ → ℝ, ContDiffOn ℝ ∞ ϑ (Ioo α β) ∧ ∀ y ∈ Ioo α β, c₀ (ϑ y) = g y

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {a : ℂ} {c₀ : ℝ → ℂ} {D : Set ℂ}

/-- flow coordinates on the basin of the source -/
private def P (_ : CF X Φ) (c₀ : ℝ → ℂ) (q : ℝ × ℝ) : ℂ := Φ q.1 (c₀ q.2)

private theorem P_smooth (F : CF X Φ) (h : Cir X Φ a c₀ D) : ContDiff ℝ ∞ (F.P c₀) :=
  F.s.comp (contDiff_fst.prodMk (h.s.comp contDiff_snd))

private theorem P_d (F : CF X Φ) (h : Cir X Φ a c₀ D) (q w : ℝ × ℝ) : fderiv ℝ (F.P c₀) q w =
    w.1 • X (F.P c₀ q) + w.2 • fderiv ℝ (Φ q.1) (c₀ q.2) (deriv c₀ q.2) := by
  have hd := ((F.P_smooth h).differentiable (by simp) q).hasFDerivAt
  have h1 : fderiv ℝ (F.P c₀) q (1, 0) = X (F.P c₀ q) := by
    have a : HasDerivAt (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
    exact (hd.comp_hasDerivAt q.1 (f := fun s : ℝ => ((s, q.2) : ℝ × ℝ)) a).unique (F.d q.1 (c₀ q.2))
  have h2 : fderiv ℝ (F.P c₀) q (0, 1) = fderiv ℝ (Φ q.1) (c₀ q.2) (deriv c₀ q.2) := by
    have a : HasDerivAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) (0, 1) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id q.2)
    exact (hd.comp_hasDerivAt q.2 (f := fun s : ℝ => ((q.1, s) : ℝ × ℝ)) a).unique
      (((F.sx q.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q.2 (h.s.differentiable (by simp) q.2).hasDerivAt)
  rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, map_smul, h1, h2]
  simp

private theorem om_P (F : CF X Φ) (h : Cir X Φ a c₀ D) (q w : ℝ × ℝ) :
    om (X (F.P c₀ q)) (fderiv ℝ (F.P c₀) q w) = w.2 * (F.J q.1 (c₀ q.2) * om (X (c₀ q.2)) (deriv c₀ q.2)) := by
  rw [F.P_d h, om_add_right, om_smul_right, om_smul_right, om_self, mul_zero, zero_add]
  congr 1
  exact F.om_push _ _ _

private theorem X_c₀ (h : Cir X Φ a c₀ D) (θ : ℝ) : X (c₀ θ) ≠ 0 := fun h0 => by
  have := h.tr θ; rw [h0] at this; simp [om] at this

private theorem P_inj' (F : CF X Φ) (h : Cir X Φ a c₀ D) (q : ℝ × ℝ) : Function.Injective (fderiv ℝ (F.P c₀) q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 := F.om_P h q w
  rw [hw] at h1
  have h2 : w.2 = 0 := by
    have : om (X (F.P c₀ q)) 0 = 0 := by simp [om]
    rw [this] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (mul_pos (F.J_pos _ _) (h.tr _)).ne'
  rw [F.P_d h, h2, zero_smul, add_zero] at hw
  exact Prod.ext ((smul_eq_zero.1 hw).resolve_right (F.ne_zero (X_c₀ h _) _)) h2

private theorem P_inj (F : CF X Φ) (h : Cir X Φ a c₀ D) {s t θ θ' : ℝ} (he : F.P c₀ (s, θ) = F.P c₀ (t, θ')) : s = t ∧ c₀ θ = c₀ θ' := by
  have h1 : Φ (s - t) (c₀ θ) = c₀ θ' := F.eq_iff.1 he
  have h2 : s = t := by
    rcases lt_trichotomy (s - t) 0 with h3 | h3 | h3
    · exact absurd ⟨θ', h1.symm⟩ (disjoint_left.1 h.dj (h.neg θ _ h3))
    · linarith
    · refine absurd ?_ (h.pos θ _ h3)
      rw [h1, h.cl]; exact Or.inr ⟨θ', rfl⟩
  exact ⟨h2, by rw [h2, sub_self, F.zero] at h1; exact h1⟩

private theorem P_bas (F : CF X Φ) (h : Cir X Φ a c₀ D) (q : ℝ × ℝ) : Tendsto (fun t => Φ (-t) (F.P c₀ q)) atTop (𝓝 a) := by
  have h1 := h.bk _ (h.neg q.2 (-1) (by norm_num))
  have h2 : Tendsto (fun t : ℝ => t + (-1 - q.1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine (h1.comp h2).congr fun t => ?_
  simp only [Function.comp, P]
  rw [F.add, F.add]; congr 1; ring

private theorem ex_P (F : CF X Φ) (h : Cir X Φ a c₀ D) {x : ℂ} (hx : Tendsto (fun t => Φ (-t) x) atTop (𝓝 a)) (hxa : x ≠ a) : ∃ q, F.P c₀ q = x := by
  obtain ⟨t, ht⟩ := (hx.eventually (h.o.mem_nhds h.mem)).exists
  obtain ⟨s, -, θ, hs⟩ := h.ex _ ht (F.ne_fix h.z hxa _)
  refine ⟨(t - s, θ), ?_⟩
  simp only [P]
  rw [hs, F.add, F.add, show t - s + s + -t = 0 by ring, F.zero]

/-- A path in the basin has smooth flow coordinates. -/
private theorem P_lift (F : CF X Φ) (h : Cir X Φ a c₀ D) {g : ℝ → ℂ} {α β : ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo α β))
    (hb : ∀ y ∈ Ioo α β, Tendsto (fun t => Φ (-t) (g y)) atTop (𝓝 a)) (ha : ∀ y ∈ Ioo α β, g y ≠ a) :
    ∃ τ ϑ : ℝ → ℝ, ContDiffOn ℝ ∞ τ (Ioo α β) ∧ ContDiffOn ℝ ∞ ϑ (Ioo α β) ∧ ∀ y ∈ Ioo α β, F.P c₀ (τ y, ϑ y) = g y := by
  classical
  have h1 : ∀ y : ℝ, ∃ q : ℝ × ℝ, y ∈ Ioo α β → F.P c₀ q = g y := fun y => by
    by_cases hy : y ∈ Ioo α β
    · obtain ⟨q, hq⟩ := F.ex_P h (hb y hy) (ha y hy); exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose q hq using h1
  have hτ : ContDiffOn ℝ ∞ (fun y => (q y).1) (Ioo α β) := fun y hy => by
    obtain ⟨G, hG, hG0, hGe⟩ := loc_inv (F.P_smooth h) (F.P_inj' h (q y))
    rw [hq y hy] at hG hGe
    have hgy := hg.contDiffAt (isOpen_Ioo.mem_nhds hy)
    refine ContDiffAt.contDiffWithinAt ((contDiffAt_fst.comp y (hG.comp y hgy)).congr_of_eventuallyEq ?_)
    filter_upwards [hgy.continuousAt.eventually hGe, isOpen_Ioo.mem_nhds hy] with v hv hv2
    exact (F.P_inj h (θ := (q v).2) (θ' := (G (g v)).2) ((hq v hv2).trans hv.symm)).1
  have he : ContDiffOn ℝ ∞ (fun y => Φ (-(q y).1) (g y)) (Ioo α β) := F.s.comp_contDiffOn (hτ.neg.prodMk hg)
  have hec : ∀ y ∈ Ioo α β, Φ (-(q y).1) (g y) = c₀ (q y).2 := fun y hy => by rw [← hq y hy]; exact F.back _ _
  obtain ⟨ϑ, hϑ, hϑe⟩ := h.lift _ α β he fun y hy => ⟨_, (hec y hy).symm⟩
  refine ⟨_, ϑ, hτ, hϑ, fun y hy => ?_⟩
  simp only [P]
  rw [hϑe y hy, F.forth]

/-- The inside of a graph loop around the source contains only one zero. -/
private theorem loop_inside (F : CF X Φ) (h : Cir X Φ a c₀ D) {u : ℝ → ℝ} (hu : Continuous u) (hup : ∀ θ, u (θ + 1) = u θ) (hu0 : ∀ θ, 0 < u θ)
    {Ω O : Set ℂ} (hI : Ins (range fun θ => F.P c₀ (u θ, θ)) Ω O) : a ∈ Ω ∧ ∀ z ∈ Ω, X z = 0 → z = a := by
  have hPc := (F.P_smooth h).continuous
  set I : Set ℂ := D ∪ F.P c₀ '' {q | q.1 < u q.2} with hId
  have hIo : IsOpen I := by
    refine h.o.union (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨G, hG, hG0, hGe⟩ := loc_inv (F.P_smooth h) (F.P_inj' h q)
    have ho : IsOpen {q : ℝ × ℝ | q.1 < u q.2} := isOpen_lt continuous_fst (hu.comp continuous_snd)
    have hc := hG.continuousAt
    have : ∀ᶠ z in 𝓝 (F.P c₀ q), G z ∈ {q : ℝ × ℝ | q.1 < u q.2} := hc.eventually (by rw [hG0]; exact ho.mem_nhds hq)
    filter_upwards [this, hGe] with z hz hz2 using ⟨G z, hz, hz2⟩
  have hper : ∀ (n : ℤ) s θ, F.P c₀ (s, θ + n) = F.P c₀ (s, θ) := fun n s θ => by
    have h1 : Function.Periodic c₀ 1 := h.per
    simp only [P]; congr 1; simpa using h1.int_mul n θ
  have hupn : ∀ (n : ℤ) θ, u (θ + n) = u θ := fun n θ => by
    have h1 : Function.Periodic u 1 := hup
    simpa using h1.int_mul n θ
  set K : Set ℂ := closure D ∪ (fun q : ℝ × ℝ => F.P c₀ (q.1 * u q.2, q.2)) '' (Icc 0 1 ×ˢ Icc 0 1) with hK
  have hKc : IsCompact K := h.b.isCompact_closure.union ((isCompact_Icc.prod isCompact_Icc).image (hPc.comp (by fun_prop)))
  have hIK : I ⊆ K := by
    rintro z (hz | ⟨⟨s, θ⟩, hs, rfl⟩)
    · exact Or.inl (subset_closure hz)
    · rcases lt_or_ge s 0 with h1 | h1
      · exact Or.inl (subset_closure (h.neg θ s h1))
      · refine Or.inr ⟨(s / u θ, Int.fract θ), ⟨⟨by have := hu0 θ; positivity, (div_le_one (hu0 θ)).2 (le_of_lt hs)⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        have e : θ = Int.fract θ + (⌊θ⌋ : ℤ) := (Int.fract_add_floor θ).symm
        have e2 : u (Int.fract θ) = u θ := by conv_rhs => rw [e, hupn]
        simp only [e2, div_mul_cancel₀ _ (hu0 θ).ne']
        conv_rhs => rw [e, hper]
  have hKI : K ⊆ I ∪ range fun θ => F.P c₀ (u θ, θ) := by
    rintro z (hz | ⟨⟨s, θ⟩, ⟨⟨hs0, hs1⟩, -⟩, rfl⟩)
    · rw [h.cl] at hz
      rcases hz with hz | ⟨θ, rfl⟩
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr ⟨(0, θ), hu0 θ, F.zero _⟩)
    · rcases hs1.lt_or_eq with h1 | h1
      · refine Or.inl (Or.inr ⟨(s * u θ, θ), ?_, rfl⟩)
        change s * u θ < u θ
        nlinarith [hu0 θ]
      · refine Or.inr ⟨θ, ?_⟩
        simp only at h1 ⊢
        rw [h1, one_mul]
  have hfr : frontier I ⊆ range fun θ => F.P c₀ (u θ, θ) := fun z hz => by
    have h1 : z ∈ K := closure_minimal hIK hKc.isClosed hz.1
    exact (hKI h1).resolve_left fun h2 => hz.2 (by rwa [hIo.interior_eq])
  have key : ∀ S : Set ℂ, IsPreconnected S → Disjoint S (range fun θ => F.P c₀ (u θ, θ)) → S ⊆ I ∨ Disjoint S I := fun S hS hd => by
    have : S ⊆ I ∪ (closure I)ᶜ := fun z hz => by
      by_cases h1 : z ∈ closure I
      · exact Or.inl (by_contra fun h2 => disjoint_left.1 hd hz (hfr ⟨h1, by rwa [hIo.interior_eq]⟩))
      · exact Or.inr h1
    rcases hS.subset_or_subset hIo isClosed_closure.isOpen_compl (disjoint_left.2 fun z h1 h2 => h2 (subset_closure h1)) this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (disjoint_left.2 fun z hz h2 => h1 hz (subset_closure h2))
  have haI : a ∈ I := Or.inl h.mem
  have hac : a ∉ range fun θ => F.P c₀ (u θ, θ) := by
    rintro ⟨θ, hθ⟩
    have h1 := F.ne_zero (X_c₀ h θ) (u θ)
    exact h1 (by change X (F.P c₀ (u θ, θ)) = 0; simp only at hθ; rw [hθ, h.z])
  have hO : Disjoint O I := (key O hI.c'.isPreconnected hI.disjC').resolve_left fun h1 =>
    hI.b' (hKc.isBounded.subset (h1.trans hIK))
  have haΩ : a ∈ Ω := by
    rcases hI.tri a with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hac
    · exact absurd haI (disjoint_left.1 hO h1)
  have hΩI : Ω ⊆ I := (key Ω hI.c.isPreconnected hI.disjC).resolve_right fun h1 => disjoint_left.1 h1 haΩ haI
  refine ⟨haΩ, fun z hz hz0 => ?_⟩
  rcases hΩI hz with h1 | ⟨q, -, rfl⟩
  · by_contra hne
    obtain ⟨t, -, ht⟩ := h.ex z h1 hne
    rw [F.fix hz0] at ht
    exact disjoint_left.1 h.dj h1 ht
  · exact absurd hz0 (F.ne_zero (X_c₀ h _) _)

end CF

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem cldm_det (A : ℂ →L[ℝ] ℂ) : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
    (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem cldm_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = ⟨(A 1).re * w.re + (A Complex.I).re * w.im, (A 1).im * w.re + (A Complex.I).im * w.im⟩ := by
  have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp <;> ring

private theorem cldn_low (p u v m s t : ℝ) :
    (p * v - m * u) * (s ^ 2 + t ^ 2) ≤ (p * v - m * u + v ^ 2 + u ^ 2) * s ^ 2 +
      2 * (-(v * m + p * u)) * (s * t) + (p * v - m * u + m ^ 2 + p ^ 2) * t ^ 2 := by
  nlinarith [sq_nonneg (v * s - m * t), sq_nonneg (p * t - u * s)]

private lemma cldn_equiv (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ M : ℂ ≃L[ℝ] ℂ, ∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩ := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    ((a • Complex.reCLM + b • Complex.imCLM).smulRight (1 : ℂ) +
      (d • Complex.imCLM).smulRight Complex.I)
    ((a⁻¹ • Complex.reCLM + (-(b / d / a)) • Complex.imCLM).smulRight (1 : ℂ) +
      (d⁻¹ • Complex.imCLM).smulRight Complex.I) (fun w => ?_) (fun w => ?_), fun w => ?_⟩
  · apply Complex.ext <;> simp <;> field_simp <;> ring
  · apply Complex.ext <;> simp <;> field_simp <;> ring
  · apply Complex.ext <;> simp

private lemma cldn_main (p u v m x y a b : ℝ) :
    ((p * v - m * u) + v ^ 2 + u ^ 2) * (x * (p * x + m * y + a)) + (-(v * m + p * u)) *
      (x * (u * x + v * y + b) + y * (p * x + m * y + a)) +
      ((p * v - m * u) + m ^ 2 + p ^ 2) * (y * (u * x + v * y + b)) =
    (p * v - m * u) * (p + v) * (x ^ 2 + y ^ 2) +
      (((p * v - m * u) + v ^ 2 + u ^ 2) * (x * a) + (-(v * m + p * u)) * (x * b + y * a) +
        ((p * v - m * u) + m ^ 2 + p ^ 2) * (y * b)) := by ring

/-- a planar source in triangular normal form -/
private theorem cldn_normalForm (X : ℂ → ℂ) (z₀ : ℂ) (hX : DifferentiableAt ℝ X z₀) (hX0 : X z₀ = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ))
    (hdet : 0 < LinearMap.det (fderiv ℝ X z₀ : ℂ →ₗ[ℝ] ℂ)) (W : Set ℂ) (hW : W ∈ 𝓝 z₀) :
    ∃ (M : ℂ ≃L[ℝ] ℂ) (a b d : ℝ), 0 < a ∧ 0 < d ∧ (∀ w, M w = ⟨a * w.re + b * w.im, d * w.im⟩) ∧
      ∀ z, Complex.normSq (M (z - z₀)) ≤ 1 → z ∈ W ∧
        (z ≠ z₀ → 0 < (starRingEnd ℂ (M (z - z₀)) * M (X z)).re) := by
  set L := fderiv ℝ X z₀ with hL
  have htr' : LinearMap.trace ℝ ℂ (L : ℂ →ₗ[ℝ] ℂ) = (L 1).re + (L Complex.I).im := by
    rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hLa := cldm_apply L
  rw [htr'] at htr
  rw [cldm_det] at hdet
  generalize (L 1).re = p at *
  generalize (L 1).im = u at *
  generalize (L Complex.I).re = m at *
  generalize (L Complex.I).im = v at *
  set δ := p * v - m * u with hδ
  set A := δ + v ^ 2 + u ^ 2 with hA
  set B := -(v * m + p * u) with hB
  set C := δ + m ^ 2 + p ^ 2 with hC
  have hA0 : 0 < A := by positivity
  have hC0 : 0 < C := by positivity
  have hACB : 0 < A * C - B ^ 2 := by
    have : A * C - B ^ 2 = 2 * δ ^ 2 + δ * (v ^ 2 + u ^ 2 + m ^ 2 + p ^ 2) := by
      simp only [hA, hB, hC, hδ]; ring
    rw [this]; positivity
  set a₀ := √A with ha₀
  have ha0 : 0 < a₀ := Real.sqrt_pos.2 hA0
  have ha2 : a₀ ^ 2 = A := Real.sq_sqrt hA0.le
  set d₀ := √(C - B ^ 2 / A) with hd₀
  have hq : 0 < C - B ^ 2 / A := by
    have : C - B ^ 2 / A = (A * C - B ^ 2) / A := by field_simp
    rw [this]; positivity
  have hd0 : 0 < d₀ := Real.sqrt_pos.2 hq
  have hd2 : d₀ ^ 2 = C - B ^ 2 / A := Real.sq_sqrt hq.le
  set b₀ := B / a₀ with hb₀
  have hab : a₀ * b₀ = B := by rw [hb₀]; field_simp
  have hbd : b₀ ^ 2 + d₀ ^ 2 = C := by rw [hd2, hb₀, div_pow, ha2]; ring
  -- the bilinear form
  have hbil : ∀ s t s' t' : ℝ, (a₀ * s + b₀ * t) * (a₀ * s' + b₀ * t') + (d₀ * t) * (d₀ * t') =
      A * (s * s') + B * (s * t' + t * s') + C * (t * t') := by
    intro s t s' t'
    rw [← ha2, ← hab, ← hbd]; ring
  have hlow : ∀ s t : ℝ, δ * (s ^ 2 + t ^ 2) ≤ (a₀ * s + b₀ * t) ^ 2 + (d₀ * t) ^ 2 := by
    intro s t
    have h1 := hbil s t s t
    have h2 := cldn_low p u v m s t
    have h3 : (p * v - m * u + v ^ 2 + u ^ 2) * s ^ 2 +
      2 * (-(v * m + p * u)) * (s * t) + (p * v - m * u + m ^ 2 + p ^ 2) * t ^ 2 =
        A * (s * s) + B * (s * t + t * s) + C * (t * t) := by ring
    rw [h3, ← h1] at h2
    linarith
  set K := A + 2 * |B| + C with hK
  have hK0 : 0 < K := by positivity
  set ε := δ * (p + v) / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  -- the linearization is a good approximation near the zero
  have hlit := hX.hasFDerivAt.isLittleO.def hε0
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 (hlit.and hW)
  set k := 1 + 1 / (δ * r ^ 2) with hk
  have hk1 : 1 < k := by have : 0 < 1 / (δ * r ^ 2) := by positivity
                         linarith
  have hkr : 1 < k ^ 2 * (δ * r ^ 2) := by
    have h1 : k * (δ * r ^ 2) = δ * r ^ 2 + 1 := by rw [hk]; field_simp
    have h2 : 0 < δ * r ^ 2 := by positivity
    have h3 : k ^ 2 * (δ * r ^ 2) = δ * r ^ 2 + 1 + k := by
      rw [pow_two, mul_assoc, h1]; linear_combination h1
    rw [h3]; linarith
  have hk0 : 0 < k := by linarith
  obtain ⟨M, hM⟩ := cldn_equiv (k * a₀) (k * b₀) (k * d₀) (by positivity) (by positivity)
  refine ⟨M, k * a₀, k * b₀, k * d₀, by positivity, by positivity, hM, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = z - z₀ := ⟨_, rfl⟩
  have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsmall : dist z z₀ < r := by
    rw [dist_eq_norm, ← hw]
    rw [← hw, hM, Complex.normSq_apply] at hz
    simp only at hz
    have h1 := hlow w.re w.im
    rw [← hw2] at h1
    have h2 : k ^ 2 * (δ * ‖w‖ ^ 2) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg k)) (le_trans (le_of_eq ?_) hz)
      ring
    by_contra hcon
    push Not at hcon
    have h3 : r ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hr.le hcon 2
    have h4 : k ^ 2 * (δ * r ^ 2) ≤ k ^ 2 * (δ * ‖w‖ ^ 2) := by gcongr
    linarith
  obtain ⟨h1, h2⟩ := hrb hsmall
  refine ⟨h2, fun hne => ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (by rw [hw]; exact sub_ne_zero.2 hne)
  rw [hX0, sub_zero, ← hw] at h1
  obtain ⟨R, hR⟩ : ∃ R, R = X z - L w := ⟨_, rfl⟩
  have hR1 : ‖R‖ ≤ ε * ‖w‖ := by rw [hR]; exact h1
  have hXz : X z = L w + R := by rw [hR]; ring
  have hval : (starRingEnd ℂ (M (z - z₀)) * M (X z)).re = k ^ 2 * (A * (w.re * (X z).re) +
      B * (w.re * (X z).im + w.im * (X z).re) + C * (w.im * (X z).im)) := by
    rw [← hbil, ← hw, hM, hM]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hval]
  refine mul_pos (by positivity) ?_
  have hmain : A * (w.re * (X z).re) + B * (w.re * (X z).im + w.im * (X z).re) +
      C * (w.im * (X z).im) = δ * (p + v) * ‖w‖ ^ 2 +
      (A * (w.re * R.re) + B * (w.re * R.im + w.im * R.re) + C * (w.im * R.im)) := by
    have e1 : (X z).re = p * w.re + m * w.im + R.re := by rw [hXz, Complex.add_re, hLa w]
    have e2 : (X z).im = u * w.re + v * w.im + R.im := by rw [hXz, Complex.add_im, hLa w]
    rw [e1, e2, hw2]
    have h := cldn_main p u v m w.re w.im R.re R.im
    rw [← hδ, ← hA, ← hB, ← hC] at h
    exact h
  rw [hmain]
  have e1 := Complex.abs_re_le_norm w
  have e2 := Complex.abs_im_le_norm w
  have e3 := Complex.abs_re_le_norm R
  have e4 := Complex.abs_im_le_norm R
  have hp : ∀ x y : ℝ, |x| ≤ ‖w‖ → |y| ≤ ‖R‖ → |x * y| ≤ ‖w‖ * ‖R‖ := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
  have f1 := neg_le_of_abs_le (hp _ _ e1 e3)
  have f2 := hp _ _ e1 e4
  have f3 := hp _ _ e2 e3
  have f4 := neg_le_of_abs_le (hp _ _ e2 e4)
  have f5 : -(|B| * (2 * (‖w‖ * ‖R‖))) ≤ B * (w.re * R.im + w.im * R.re) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have f6 : -(K * (‖w‖ * ‖R‖)) ≤ A * (w.re * R.re) + B * (w.re * R.im + w.im * R.re) +
      C * (w.im * R.im) := by
    have g1 := mul_le_mul_of_nonneg_left f1 hA0.le
    have g2 := mul_le_mul_of_nonneg_left f4 hC0.le
    rw [hK]
    linarith
  have f7 : K * (‖w‖ * ‖R‖) ≤ δ * (p + v) / 2 * ‖w‖ ^ 2 := by
    calc K * (‖w‖ * ‖R‖) ≤ K * (‖w‖ * (ε * ‖w‖)) := by gcongr
      _ = δ * (p + v) / 2 * ‖w‖ ^ 2 := by rw [hε]; field_simp
  have f8 : 0 < δ * (p + v) / 2 * ‖w‖ ^ 2 := by positivity
  linarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem lyap_bk {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {z : ℂ} (hz : X z = 0) {Q : ℂ → ℝ} (hQ : ContDiff ℝ ∞ Q) {q : ℝ}
    (hcpt : IsCompact {w | Q w ≤ q}) (hQ0 : Q z = 0)
    (hpos : ∀ w, Q w ≤ q → w ≠ z → 0 < Q w ∧ 0 < fderiv ℝ Q w (X w)) :
    ∀ x, Q x ≤ q → Tendsto (fun t => Φ (-t) x) atTop (𝓝 z) ∧ ∀ t ≥ 0, Q (Φ (-t) x) ≤ Q x := by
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

/-- A source with positive trace and determinant is surrounded by a closed transversal. -/
private theorem cir_exists {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {a : ℂ} (ha : X a = 0)
    (htr : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ)) {W : Set ℂ} (hW : W ∈ 𝓝 a) :
    ∃ (c₀ : ℝ → ℂ) (D V : Set ℂ), Cir X Φ a c₀ D ∧ closure D ⊆ W ∧ IsOpen V ∧ a ∈ V ∧ closure V ⊆ D ∧ ∀ x ∉ V, ∀ t ≥ 0, Φ t x ∉ V := by
  obtain ⟨M, α, β, γ, hα, hγ, hM, H⟩ := cldn_normalForm X a (F.Xs.differentiable (by simp) a) ha htr hdet W hW
  set g : ℂ → ℝ := fun z => Complex.normSq (M (z - a)) with hg
  have hns : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    have : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := funext Complex.normSq_apply
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hgs : ContDiff ℝ ∞ g := hns.comp (M.contDiff.comp (contDiff_id.sub contDiff_const))
  have hgc := hgs.continuous
  have hga : g a = 0 := by simp [hg]
  have hgpos : ∀ z, z ≠ a → 0 < g z := fun z hz => Complex.normSq_pos.2 fun h0 => hz (sub_eq_zero.1 (M.injective (by rw [h0, map_zero])))
  -- derivative of `g` along a curve
  have hgd : ∀ {σ : ℝ → ℂ} {v : ℂ} {t : ℝ}, HasDerivAt σ v t → HasDerivAt (fun t => g (σ t)) (2 * (starRingEnd ℂ (M (σ t - a)) * M v).re) t := by
    intro σ v t hσ
    have h1 : HasDerivAt (fun t => M (σ t - a)) (M v) t := M.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hσ.sub_const a)
    have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine (((r.mul r).add (i.mul i)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [hg, Complex.normSq_apply])
    simp; ring
  have hgX : ∀ z, fderiv ℝ g z (X z) = 2 * (starRingEnd ℂ (M (z - a)) * M (X z)).re := fun z => by
    have h1 := (hgs.differentiable (by simp) z).hasFDerivAt
    have h2 := F.d 0 z
    rw [F.zero] at h2
    have h3 := hgd h2
    rw [← F.zero z] at h1
    have h4 := h1.comp_hasDerivAt (0 : ℝ) h2
    rw [F.zero] at h4 h3
    exact h4.unique h3
  have hgle : {w | g w ≤ 1} = (fun w => a + M.symm w) '' closedBall 0 1 := by
    ext z; constructor
    · intro hz
      refine ⟨M (z - a), ?_, by simp⟩
      rw [mem_closedBall_zero_iff]
      have : ‖M (z - a)‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; exact hz
      nlinarith [norm_nonneg (M (z - a))]
    · rintro ⟨w, hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      change Complex.normSq _ ≤ 1
      rw [add_sub_cancel_left, M.apply_symm_apply, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
  have hcpt : IsCompact {w | g w ≤ 1} := by
    rw [hgle]; exact (isCompact_closedBall 0 1).image (continuous_const.add M.symm.continuous)
  have hpos : ∀ w, g w ≤ 1 → w ≠ a → 0 < g w ∧ 0 < fderiv ℝ g w (X w) := fun w hw hne =>
    ⟨hgpos w hne, by rw [hgX]; have := (H w hw).2 hne; linarith⟩
  have hbk := lyap_bk F ha hgs hcpt hga hpos
  -- strict monotonicity along backward orbits
  have hanti : ∀ x, g x ≤ 1 → x ≠ a → StrictAntiOn (fun t => g (Φ (-t) x)) (Ici 0) := fun x hx hxa => by
    have hd : ∀ t, HasDerivAt (fun t => g (Φ (-t) x)) (2 * (starRingEnd ℂ (M (Φ (-t) x - a)) * M (-X (Φ (-t) x))).re) t := fun t => hgd (F.neg.d t x)
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv, map_neg, mul_neg, Complex.neg_re]
    have := (H _ (((hbk x hx).2 t (le_of_lt ht)).trans hx)).2 (F.ne_fix ha hxa _)
    linarith
  have hback : ∀ x, x ≠ a → ∀ t > 0, g (Φ t x) ≤ 1 → g x < g (Φ t x) := fun x hx t ht h1 => by
    have := hanti _ h1 (F.ne_fix ha hx t) (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (le_of_lt ht : (0 : ℝ) ≤ t) ht
    simp only [neg_zero, F.zero] at this
    rwa [F.back] at this
  -- the curve
  set c₀ : ℝ → ℂ := fun θ => a + M.symm (Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)) with hc₀
  have hMc : ∀ θ, M (c₀ θ - a) = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := fun θ => by simp [hc₀]
  have hgc₀ : ∀ θ, g (c₀ θ) = 1 := fun θ => by
    change Complex.normSq _ = 1
    rw [hMc, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hc₀a : ∀ θ, c₀ θ ≠ a := fun θ he => by have := hgc₀ θ; rw [he, hga] at this; norm_num at this
  have hrange : ∀ z, g z = 1 → z ∈ range c₀ := fun z hz => by
    have h1 : ‖M (z - a)‖ = 1 := by
      have : ‖M (z - a)‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact hz
      nlinarith [norm_nonneg (M (z - a))]
    refine ⟨Complex.arg (M (z - a)) / (2 * Real.pi), ?_⟩
    have h2 := Complex.norm_mul_exp_arg_mul_I (M (z - a))
    rw [h1, Complex.ofReal_one, one_mul] at h2
    simp only [hc₀]
    rw [mul_div_cancel₀ _ (by positivity), h2, M.symm_apply_apply]; ring
  have hexp : ∀ θ, HasDerivAt (fun θ : ℝ => Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))
      ((2 * Real.pi) • (Complex.I * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => 2 * Real.pi * θ) (2 * Real.pi) θ := by simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
    refine ((h1.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    rw [Complex.real_smul]; ring
  have hcd : ∀ θ, HasDerivAt c₀ (M.symm ((2 * Real.pi) • (Complex.I * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)))) θ := fun θ =>
    ((M.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hexp θ))).const_add a
  have hoD : IsOpen {z | g z < 1} := isOpen_lt hgc continuous_const
  have hnegD : ∀ θ, ∀ t < 0, g (Φ t (c₀ θ)) < 1 := fun θ t ht => by
    have := hanti _ (hgc₀ θ).le (hc₀a θ) (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (by linarith : (0 : ℝ) ≤ -t) (by linarith)
    simp only [neg_zero, F.zero, neg_neg, hgc₀] at this
    exact this
  have hcl : closure {z | g z < 1} = {z | g z < 1} ∪ range c₀ := by
    apply Subset.antisymm
    · intro z hz
      have h1 : g z ≤ 1 := closure_minimal (t := {z | g z ≤ 1}) (fun w (hw : g w < 1) => hw.le) (isClosed_le hgc continuous_const) hz
      rcases h1.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (hrange z h2)
    · refine union_subset subset_closure ?_
      rintro _ ⟨θ, rfl⟩
      have h1 : Tendsto (fun t => Φ t (c₀ θ)) (𝓝[<] 0) (𝓝 (c₀ θ)) := by
        have := (F.ct (c₀ θ)).tendsto 0; rw [F.zero] at this; exact this.mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht => hnegD θ t ht)
  have hcl1 : ∀ z ∈ closure {z | g z < 1}, g z ≤ 1 := fun z hz =>
    closure_minimal (t := {z | g z ≤ 1}) (fun w (hw : g w < 1) => hw.le) (isClosed_le hgc continuous_const) hz
  refine ⟨c₀, {z | g z < 1}, {z | g z < 1 / 4}, ?_, fun z hz => (H z (hcl1 z hz)).1, isOpen_lt hgc continuous_const, ?_, fun z hz => ?_, fun x hx t ht hcon => ?_⟩
  · refine ⟨?_, fun t => ?_, fun s t he => ?_, hoD, hcl, ?_, hcpt.isBounded.subset fun z (hz : g z < 1) => hz.le, ?_, ha, fun θ => ?_, hnegD, fun θ t ht hcon => ?_, fun x hx => (hbk x (le_of_lt hx)).1, fun x hx hxa => ?_, fun f α β hf hfc => ?_⟩
    · exact contDiff_const.add (M.symm.contDiff.comp (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp))
    · simp only [hc₀]
      congr 2
      rw [show ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic]
    · have h1 := congrArg (fun z => M (z - a)) he
      simp only [hMc] at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨n, ?_⟩
      have h2 := congrArg Complex.im hn
      simp at h2
      have h3 : 2 * Real.pi * (s - (t + n)) = 0 := by linarith
      have := (mul_eq_zero.1 h3).resolve_left (by positivity)
      linarith
    · rw [disjoint_left]; rintro _ (hz : g _ < 1) ⟨θ, rfl⟩; rw [hgc₀] at hz; exact lt_irrefl _ hz
    · change g a < 1; rw [hga]; norm_num
    · -- transversality
      have h1 := (H _ (hgc₀ θ).le).2 (hc₀a θ)
      rw [hMc] at h1
      set e := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) with he
      rw [(hcd θ).deriv]
      have h2 := om_map M.toContinuousLinearMap (X (c₀ θ)) (M.symm ((2 * Real.pi) • (Complex.I * e)))
      have h3 : om (M 1) (M Complex.I) = α * γ := by rw [hM, hM]; simp [om]
      change om (M _) (M _) = om (M 1) (M Complex.I) * _ at h2
      rw [M.apply_symm_apply, h3, om_smul_right] at h2
      have h4 : om (M (X (c₀ θ))) (Complex.I * e) = (starRingEnd ℂ e * M (X (c₀ θ))).re := by simp [om]; ring
      rw [h4] at h2
      have h5 : 0 < α * γ * om (X (c₀ θ)) (M.symm ((2 * Real.pi) • (Complex.I * e))) := by rw [← h2]; positivity
      exact pos_of_mul_pos_right h5 (by positivity)
    · have h1 := hback (c₀ θ) (hc₀a θ) t ht (hcl1 _ hcon)
      rw [hgc₀] at h1
      exact absurd (hcl1 _ hcon) (not_le.2 h1)
    · -- every orbit leaves
      by_contra hcon
      push Not at hcon
      have hx1 : g x < 1 := hx
      have hstay : ∀ t ≥ 0, g (Φ t x) < 1 := fun t ht => by
        by_contra h1
        push Not at h1
        have h2 : ContinuousOn (fun t => g (Φ t x)) (Icc 0 t) := (hgc.comp (F.ct x)).continuousOn
        obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht h2 ⟨by simp only [F.zero]; exact hx1.le, h1⟩
        have hs0 : 0 < s := by
          rcases hs.1.lt_or_eq with h3 | h3
          · exact h3
          · rw [← h3] at hs1; simp only [F.zero] at hs1; linarith
        exact hcon s hs0 (hrange _ hs1)
      have hge : ∀ t ≥ 0, g x ≤ g (Φ t x) := fun t ht => by
        rcases ht.lt_or_eq with h3 | h3
        · exact (hback x hxa t h3 (hstay t ht).le).le
        · rw [← h3, F.zero]
      have hK : IsCompact ({w | g w ≤ 1} ∩ {w | g x ≤ g w}) := hcpt.inter_right (isClosed_le continuous_const hgc)
      have hcont : Continuous fun w => fderiv ℝ g w (X w) := (hgs.continuous_fderiv (by simp)).clm_apply F.Xs.continuous
      obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn ⟨x, hx1.le, le_refl (g x)⟩ hcont.continuousOn
      have hc : 0 < fderiv ℝ g w (X w) := (hpos w hw.1 fun h => by
        have h1 := hw.2; rw [h] at h1; change g x ≤ g a at h1; rw [hga] at h1; linarith [hgpos x hxa]).2
      have hdg : ∀ t, HasDerivAt (fun t => g (Φ t x)) (fderiv ℝ g (Φ t x) (X (Φ t x))) t := fun t =>
        (hgs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (F.d t x)
      set m := fderiv ℝ g w (X w) with hm
      have h1 : ∀ t ≥ 0, m * t ≤ g (Φ t x) - g x := fun t ht => by
        have := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := fun t => g (Φ t x)) (fun t _ => (hdg t).continuousAt.continuousWithinAt)
          (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) (C := m) (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hdg t).deriv]; exact hmin ⟨(hstay t (le_of_lt ht)).le, hge t (le_of_lt ht)⟩) 0 (self_mem_Ici) t ht ht
        simpa [F.zero] using this
      have h2 := h1 (1 / m) (by positivity)
      rw [mul_one_div_cancel hc.ne'] at h2
      linarith [hstay (1 / m) (by positivity), hgpos x hxa]
    · obtain ⟨ϑ, h1, h2⟩ := circ_lift (g := fun y => M (f y - a)) (α := α) (β := β) (M.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)) (fun y hy => by
        obtain ⟨θ, hθ⟩ := hfc y hy
        rw [← hθ, hMc, Complex.norm_exp_ofReal_mul_I])
      refine ⟨ϑ, h1, fun y hy => ?_⟩
      simp only [hc₀]
      rw [← h2 y hy, M.symm_apply_apply]; ring
  · change g a < 1 / 4; rw [hga]; norm_num
  · have h1 : g z ≤ 1 / 4 := closure_minimal (t := {z | g z ≤ 1 / 4}) (fun w (hw : g w < 1 / 4) => hw.le) (isClosed_le hgc continuous_const) hz
    change g z < 1; linarith
  · have h1 : g (Φ t x) < 1 / 4 := hcon
    have hx' : 1 / 4 ≤ g x := not_lt.1 hx
    have hxa : x ≠ a := fun h => by rw [h, hga] at hx'; norm_num at hx'
    rcases ht.lt_or_eq with h3 | h3
    · have := hback x hxa t h3 (by linarith); linarith
    · rw [← h3, F.zero] at h1; linarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace CF

variable {X Y : ℂ → ℂ} {Φ Ψ : ℝ → ℂ → ℂ}

/-- Orbits of proportional fields agree up to a change of time. -/
private theorem reparam (F : CF X Φ) (G : CF Y Ψ) {x z : ℂ} (h : Tendsto (fun t => Φ t x) atTop (𝓝 z)) (hx : X x ≠ 0)
    (hk : ∀ t ≥ 0, ∃ k : ℝ, 0 < k ∧ Y (Φ t x) = k • X (Φ t x)) (hz : ∀ᶠ w in 𝓝 z, Y w = X w) :
    Tendsto (fun t => Ψ t x) atTop (𝓝 z) ∧ ∀ t ≥ 0, ∃ s ≥ 0, Ψ t x = Φ s x := by
  have hXne : ∀ t, X (Φ t x) ≠ 0 := F.ne_zero hx
  have hYne : ∀ t ≥ 0, Y (Φ t x) ≠ 0 := fun t ht => by
    obtain ⟨k, h1, h2⟩ := hk t ht
    rw [h2]; exact smul_ne_zero h1.ne' (hXne t)
  set κ : ℝ → ℝ := fun t => ‖X (Φ |t| x)‖ / ‖Y (Φ |t| x)‖ with hκ
  have hκc : Continuous κ := by
    have h1 : Continuous fun t : ℝ => Φ |t| x := (F.ct x).comp continuous_abs
    exact (F.Xs.continuous.comp h1).norm.div (G.Xs.continuous.comp h1).norm fun t => norm_ne_zero_iff.2 (hYne _ (abs_nonneg t))
  have hκ0 : ∀ t, 0 < κ t := fun t => div_pos (norm_pos_iff.2 (hXne _)) (norm_pos_iff.2 (hYne _ (abs_nonneg t)))
  have hκX : ∀ t ≥ 0, X (Φ t x) = κ t • Y (Φ t x) := fun t ht => by
    obtain ⟨k, h1, h2⟩ := hk t ht
    have h3 : κ t = k⁻¹ := by
      simp only [hκ]; rw [abs_of_nonneg ht, h2, norm_smul, Real.norm_eq_abs, abs_of_pos h1]
      have := norm_ne_zero_iff.2 (hXne t); field_simp
    rw [h3, h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  set T : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, κ u with hT
  have hTd : ∀ s, HasDerivAt T (κ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hκc.intervalIntegrable _ _) (hκc.stronglyMeasurableAtFilter _ _) hκc.continuousAt
  have hT0 : T 0 = 0 := by simp [hT]
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun s => (hTd s).continuousAt
  have hTm : StrictMono T := strictMono_of_deriv_pos fun s => by rw [(hTd s).deriv]; exact hκ0 s
  have key : ∀ s ≥ 0, Ψ (T s) x = Φ s x := fun s hs => by
    have h1 : ∀ s ≥ 0, HasDerivAt (fun s => Ψ (-(T s)) (Φ s x)) 0 s := fun s hs => by
      have hf := (G.s.differentiable (by simp) (-(T s), Φ s x)).hasFDerivAt
      have h2 := hf.comp_hasDerivAt s ((hTd s).neg.prodMk (F.d s x))
      refine h2.congr_deriv ?_
      have e1 : fderiv ℝ (fun p : ℝ × ℂ => Ψ p.1 p.2) (-(T s), Φ s x) (1, 0) = Y (Ψ (-(T s)) (Φ s x)) :=
        (hf.comp_hasDerivAt (-(T s)) (f := fun u : ℝ => ((u, Φ s x) : ℝ × ℂ)) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).unique (G.d _ _)
      have e2 : fderiv ℝ (fun p : ℝ × ℂ => Ψ p.1 p.2) (-(T s), Φ s x) (0, Y (Φ s x)) = Y (Ψ (-(T s)) (Φ s x)) := by
        rw [← G.push]
        have a1 : HasFDerivAt (fun z : ℂ => ((-(T s), z) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) (Φ s x) := hasFDerivAt_prodMk_right _ _
        have a3 : fderiv ℝ (Ψ (-(T s))) (Φ s x) = _ := (hf.comp (Φ s x) a1).fderiv
        rw [a3]; rfl
      have e4 : ((-(κ s), X (Φ s x)) : ℝ × ℂ) = (-(κ s)) • ((1 : ℝ), (0 : ℂ)) + κ s • ((0 : ℝ), Y (Φ s x)) := by
        rw [hκX s hs]; ext <;> simp
      rw [e4, map_add, map_smul, map_smul, e1, e2, neg_smul, neg_add_cancel]
    have h2 := constant_of_has_deriv_right_zero (f := fun s => Ψ (-(T s)) (Φ s x)) (a := 0) (b := s)
      (fun u hu => (h1 u hu.1).continuousAt.continuousWithinAt) (fun u hu => (h1 u hu.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
    simp only [hT0, neg_zero, G.zero, F.zero] at h2
    have h3 := G.forth (T s) (Φ s x)
    rwa [h2] at h3
  have hTtop : Tendsto T atTop atTop := by
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h.eventually hz)
    set s₁ := max s₀ 0 with hs₁
    have h1 : ∀ s ≥ s₁, T s₁ + (s - s₁) ≤ T s := fun s hs => by
      have h2 : ∀ u ∈ Icc s₁ s, κ u = 1 := fun u hu => by
        have hu0 : 0 ≤ u := (le_max_right _ _).trans hu.1
        simp only [hκ]; rw [abs_of_nonneg hu0, hs₀ u ((le_max_left _ _).trans hu.1), div_self (norm_ne_zero_iff.2 (hXne u))]
      have h3 : T s - T s₁ = ∫ u in s₁..s, κ u := intervalIntegral.integral_interval_sub_left (hκc.intervalIntegrable _ _) (hκc.intervalIntegrable _ _)
      have h4 : ∫ u in s₁..s, κ u = ∫ u in s₁..s, (1 : ℝ) := intervalIntegral.integral_congr fun u hu => h2 u (by rwa [uIcc_of_le hs] at hu)
      rw [h4, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h3; linarith
    refine tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop s₁] with s hs using h1 s hs) ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hsurj : ∀ t ≥ 0, ∃ s ≥ 0, T s = t := fun t ht => by
    obtain ⟨b, hb, hb0⟩ := ((hTtop.eventually_ge_atTop t).and (eventually_ge_atTop 0)).exists
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hb0 hTc.continuousOn (show t ∈ Icc (T 0) (T b) from ⟨by rw [hT0]; exact ht, hb⟩)
    exact ⟨s, hs.1, hst⟩
  refine ⟨fun U hU => ?_, fun t ht => ?_⟩
  · obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h.eventually hU)
    rw [mem_map]
    filter_upwards [eventually_ge_atTop (max 0 (T s₀))] with t ht
    obtain ⟨s, hs, hst⟩ := hsurj t ((le_max_left _ _).trans ht)
    change Ψ t x ∈ U
    rw [← hst, key s hs]
    exact hs₀ s (hTm.le_iff_le.1 (by rw [hst]; exact (le_max_right _ _).trans ht))
  · obtain ⟨s, hs, hst⟩ := hsurj t ht
    exact ⟨s, hs, by rw [← hst, key s hs]⟩

end CF

/-- Cancelling a source and a saddle of positive divergence. -/
private theorem cancel_im {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {e : ℂ → V 1} {ρ r : ℝ} {O : Set (V 1)} (hr : 1 < r) (hO : IsOpen O)
    {t : ℝ} {e₁ : ℂ → V 1} (h : Sta H e ρ r O t e₁) {s : ℝ} (hs : s = 1 ∨ s = -1) {Y : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF Y Φ)
    (hY : ∀ z ∈ ball (0 : ℂ) r, Y =ᶠ[𝓝 z] sg s e₁) {U : Set ℂ} (hU : IsOpen U) (hUr : U ⊆ ball 0 r) {z₁ z₂ y : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (h₁ : Y z₁ = 0) (h₁d : 0 < LinearMap.det (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ)) (h₁v : 0 < dv Y z₁)
    (h₂ : Y z₂ = 0) (h₂d : LinearMap.det (fderiv ℝ Y z₂ : ℂ →ₗ[ℝ] ℂ) < 0) (h₂v : 0 < dv Y z₂)
    (honly : ∀ z ∈ U, Y z = 0 → z = z₁ ∨ z = z₂) (hc : Conn Y Φ y z₁ z₂) (hyU : ∀ t, Φ t y ∈ U) :
    ∃ (t' : ℝ) (e₂ : ℂ → V 1), Sta H e ρ r O t' e₂ ∧ (∀ z ∉ U, e₂ =ᶠ[𝓝 z] e₁) ∧ ∀ z ∈ U, sg s e₂ z ≠ 0 := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hz12 : z₁ ≠ z₂ := by rintro rfl; linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hy0, hyb, hyt⟩ := hc
  have hdvc := dv_cont F.Xs
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem (hU.mem_nhds hz₁) (isOpen_ne.mem_nhds hz12)) ((isOpen_ne_fun hdvc continuous_const).mem_nhds h₁v.ne'))
  obtain ⟨ε, hε, HR⟩ := h.opR hH hr hO hs (W := fun _ => 1) contDiff_const (fun _ => one_pos) (isCompact_closedBall z₁ δ)
    (fun z hz => hUr (hδU hz).1.1) (fun z hz => by
      have e1 : (fun z => (1 : ℝ) • sg s e₁ z) = sg s e₁ := funext fun z => one_smul _ _
      rw [e1]; unfold dv
      rw [← (hY z (hUr (hδU hz).1.1)).fderiv_eq]; exact (hδU hz).2)
  obtain ⟨g, Q, q, hg, hQ, hq, hNc, hNW, hsupp, hgε, hg0, hdg0, hQ0, hpos, hlin⟩ :=
    exists_exact_change_fderiv_eq_smul_id Y F.Xs z₁ h₁ (by rw [trace_eq_dv]; exact h₁v) h₁d (closedBall z₁ δ) (closedBall_mem_nhds z₁ hδ) ε hε
  have hNU : ∀ z, Q z ≤ q → z ∈ U := fun z hz => (hδU (hNW hz)).1.1
  have hNz₂ : q < Q z₂ := by
    by_contra hcon
    exact (hδU (hNW (not_lt.1 hcon))).1.2 rfl
  have hgK : tsupport g ⊆ closedBall z₁ δ := fun z hz => hNW (show Q z ≤ q from le_of_lt (hsupp hz))
  obtain ⟨t', e₂, k, h2, hoff, hk⟩ := HR g hg hgK hgε
  set X₁ : ℂ → ℂ := sg s e₂ with hX₁
  have hX₁s : ContDiff ℝ ∞ X₁ := sg_smooth s h2.im.1
  set Y₁ : ℂ → ℂ := fun z => Y z + ham g z with hY₁
  have hY₁s : ContDiff ℝ ∞ Y₁ := F.Xs.add (ham_smooth hg)
  have hk' : ∀ z ∈ ball (0 : ℂ) r, 0 < k z ∧ X₁ z = k z • Y₁ z := fun z hz => by
    obtain ⟨a1, a2⟩ := hk z (ball_subset_ball h2.rs.le hz)
    refine ⟨a1, ?_⟩
    have a3 : sg s e₂ z = _ := a2
    simp only [hX₁, hY₁]
    rw [a3, (hY z hz).eq_of_nhds]; try simp only [one_smul]
  have hYoff : ∀ z, q ≤ Q z → Y₁ z = Y z := fun z hz => by
    simp only [hY₁]; rw [ham_off fun hm => absurd (hsupp hm) (not_lt.2 hz), add_zero]
  have hY₁0 : Y₁ z₁ = 0 := by
    have : ham g z₁ = 0 := by apply Complex.ext <;> simp [ham, dt, ds, hdg0]
    simp only [hY₁]; rw [this, h₁, add_zero]
  have hz₁r := hUr hz₁
  have hz₂r := hUr hz₂
  have hX₁0 : X₁ z₁ = 0 := by rw [(hk' z₁ hz₁r).2, hY₁0, smul_zero]
  have hX₁U : ∀ z ∈ U, X₁ z = 0 → z = z₁ ∨ z = z₂ := fun z hz h0 => by
    rw [(hk' z (hUr hz)).2, smul_eq_zero, or_iff_right (hk' z (hUr hz)).1.ne'] at h0
    by_cases hz1 : z = z₁
    · exact Or.inl hz1
    rcases le_total (Q z) q with h3 | h3
    · have h4 := (hpos z h3 hz1).2.2
      have h5 : Y z + (⟨dt g z, -ds g z⟩ : ℂ) = 0 := h0
      rw [h5, map_zero] at h4; exact absurd h4 (lt_irrefl _)
    · rw [hYoff z h3] at h0; exact honly z hz h0
  -- near the saddle nothing has changed
  have hz₂n : X₁ =ᶠ[𝓝 z₂] Y := by
    have h3 : z₂ ∉ closedBall z₁ δ := fun h4 => (hδU h4).1.2 rfl
    have h5 : ∀ᶠ w in 𝓝 z₂, w ∉ closedBall z₁ δ := isClosed_closedBall.isOpen_compl.mem_nhds h3
    filter_upwards [h5, hY z₂ hz₂r] with w h6 h7
    have h8 := hoff w h6
    rw [h7]; simp only [hX₁, sg, charField, dt, ds, h8.eq_of_nhds, h8.fderiv_eq]
  -- the first point of the level
  have hγne : ∀ t, Φ t y ≠ z₁ := fun t h0 => F.ne_zero hy0 t (by rw [h0]; exact h₁)
  have hQγ : Continuous fun t => Q (Φ t y) := hQ.continuous.comp (F.ct y)
  have hQd : ∀ t, HasDerivAt (fun t => Q (Φ t y)) (fderiv ℝ Q (Φ t y) (Y (Φ t y))) t := fun t =>
    (hQ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (F.d t y)
  have hlevel : ∀ a b, a < b → ∀ m ≤ q, m ≤ Q (Φ a y) → m < Q (Φ b y) := fun a b hab m hm ha =>
    lt_of_le_of_hasDerivWithinAt_pos_at_level (g := fun t => Q (Φ t y)) hab hQγ.continuousOn
      (fun u _ hu => ⟨_, (hpos (Φ u y) (le_of_eq_of_le hu hm) (hγne u)).2.1, (hQd u).hasDerivWithinAt⟩) ha
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, Q (Φ t₀ y) = q := by
    have a1 : ∀ᶠ t in atTop, Q (Φ (-t) y) < q :=
      ((hQ.continuous.tendsto z₁).comp hyb).eventually (gt_mem_nhds (by rw [hQ0]; exact hq))
    have a2 : ∀ᶠ t in atTop, q < Q (Φ t y) :=
      ((hQ.continuous.tendsto z₂).comp hyt).eventually (lt_mem_nhds hNz₂)
    obtain ⟨a, ha⟩ := a1.exists
    obtain ⟨b, hb⟩ := a2.exists
    exact mem_range_of_exists_le_of_exists_ge hQγ ⟨-a, ha.le⟩ ⟨b, hb.le⟩
  set w₀ := Φ t₀ y with hw₀
  have hγq : ∀ t ≥ 0, q ≤ Q (Φ t w₀) := fun t ht => by
    rw [hw₀, F.add]
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h, zero_add, ht₀]
    · exact (hlevel t₀ (t + t₀) (by linarith) q le_rfl ht₀.ge).le
  -- the flow of the new field
  obtain ⟨Z, Ψ, G, hZ⟩ := cut_ex hX₁s r hr0
  have hZe : ∀ z ∈ ball (0 : ℂ) r, Z z = X₁ z := fun z hz => (hZ z hz).eq_of_nhds
  have hwU : ∀ t, Φ t w₀ ∈ U := fun t => by rw [hw₀, F.add]; exact hyU _
  obtain ⟨hσt, hσU⟩ := F.reparam G (x := w₀) (z := z₂) (F.tendsto_shift hyt t₀) (F.ne_zero hy0 t₀) (fun t ht => by
      obtain ⟨a1, a2⟩ := hk' _ (hUr (hwU t))
      exact ⟨_, a1, by rw [hZe _ (hUr (hwU t)), a2, hYoff _ (hγq t ht)]⟩) (by
      filter_upwards [hz₂n, hZ z₂ hz₂r] with w h3 h4; rw [h4, h3])
  have hbk := lyap_bk G (z := z₁) (by rw [hZe _ hz₁r]; exact hX₁0) hQ hNc hQ0 (fun w hw hne => ⟨(hpos w hw hne).1, by
    have h3 := hUr (hNU w hw)
    rw [hZe w h3, (hk' w h3).2, map_smul]
    exact mul_pos (hk' w h3).1 (hpos w hw hne).2.2⟩) w₀ ht₀.le
  set σ₁ : ℝ → ℂ := fun t => Ψ t w₀ with hσ₁
  have hσ₁U : ∀ t, σ₁ t ∈ U := fun t => by
    rcases le_total 0 t with ht | ht
    · obtain ⟨s', -, h3⟩ := hσU t ht
      simp only [hσ₁]; rw [h3]; exact hwU s'
    · have h3 := hbk.2 (-t) (by linarith)
      rw [neg_neg] at h3
      exact hNU _ (h3.trans ht₀.le)
  have hσ₁d : ∀ t, HasDerivAt σ₁ (X₁ (σ₁ t)) t := fun t => by
    have := G.d t w₀
    rwa [hZe _ (hUr (hσ₁U t))] at this
  have hσ₁b : Tendsto σ₁ atBot (𝓝 z₁) := by
    have := hbk.1.comp tendsto_neg_atBot_atTop
    refine this.congr fun t => ?_
    simp [hσ₁]
  have hσ₁t : Tendsto σ₁ atTop (𝓝 z₂) := hσt
  -- linear parts
  have hτ : 0 < LinearMap.trace ℝ ℂ (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) / 2 := by rw [trace_eq_dv]; exact half_pos h₁v
  have hlin' : fderiv ℝ Y₁ z₁ = (LinearMap.trace ℝ ℂ (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) / 2) • ContinuousLinearMap.id ℝ ℂ := hlin
  set τ := LinearMap.trace ℝ ℂ (fderiv ℝ Y z₁ : ℂ →ₗ[ℝ] ℂ) / 2 with hτd
  obtain ⟨m, hm, hmD⟩ := deriv_prop (k := k) hX₁s hY₁s (by
    filter_upwards [isOpen_ball.mem_nhds hz₁r] with w hw using hk' w hw) hY₁0 (by
      rw [hlin', cldh_det]; simp; exact hτ.ne') (h2.dv_ne hH hs (ball_subset_ball h2.rs.le hz₁r) hX₁0)
  obtain ⟨W, hW, hW0, hWd, hWh⟩ := exists_exact_change_cancel_zeros X₁ hX₁s z₁ z₂ hX₁0 (m * τ) (mul_pos hm hτ) (by rw [hmD, hlin', smul_smul])
    (by rw [hz₂n.eq_of_nhds]; exact h₂) (by rw [hz₂n.fderiv_eq]; exact h₂d) (by rw [hz₂n.fderiv_eq, trace_eq_dv]; exact h₂v) σ₁ hσ₁d hσ₁b hσ₁t
  set K := insert z₁ (insert z₂ (range σ₁)) with hK
  have hWs : ContDiff ℝ ∞ fun p => W p • X₁ p := hW.smul hX₁s
  have hKo : IsOpen ({k | dv (fun p => W p • X₁ p) k ≠ 0} ∩ U) := (isOpen_ne_fun (dv_cont hWs) continuous_const).inter hU
  have hKD : K ⊆ {k | dv (fun p => W p • X₁ p) k ≠ 0} ∩ U := fun k hk => ⟨(hWd k hk).ne', by
    rcases hk with rfl | rfl | ⟨t, rfl⟩
    · exact hz₁
    · exact hz₂
    · exact hσ₁U t⟩
  have hKc : IsCompact K := by
    have hc : Continuous σ₁ := G.ct w₀
    have a1 : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop (E := ℝ)
    have b1 := (hσ₁b.comp (tendsto_neg_atTop_atBot.comp a1)).isCompact_insert_range_of_cocompact
      (hc.comp (continuous_neg.comp continuous_abs))
    have b2 := (hσ₁t.comp a1).isCompact_insert_range_of_cocompact (hc.comp continuous_abs)
    convert b1.union b2 using 1
    ext p
    constructor
    · rintro (h | h | ⟨t, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rcases le_total t 0 with h | h
        · exact Or.inl (Or.inr ⟨t, by simp [abs_of_nonpos h]⟩)
        · exact Or.inr (Or.inr ⟨t, by simp [abs_of_nonneg h]⟩)
    · rintro ((h | ⟨t, rfl⟩) | (h | ⟨t, rfl⟩))
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
  obtain ⟨L, hLc, hKL, hLU⟩ := exists_compact_between hKc hKo hKD
  obtain ⟨ε', hε', HR'⟩ := h2.opR hH hr hO hs hW hW0 hLc (fun z hz => hUr (hLU hz).2) (fun z hz => (hLU hz).1)
  obtain ⟨g', hg', -, hgs, hgε', hg0'⟩ := hWh (interior L) isOpen_interior hKL ε' hε'
  obtain ⟨t'', e₃, k', h3, hoff', hk''⟩ := HR' g' hg' (hgs.trans interior_subset) hgε'
  refine ⟨t'', e₃, h3, fun z hz => ?_, fun z hz h0 => ?_⟩
  · exact (hoff' z fun h => hz (hLU h).2).trans (hoff z fun h => hz (hδU h).1.1)
  · obtain ⟨a1, a2⟩ := hk'' z (ball_subset_ball h3.rs.le (hUr hz))
    rw [a2, smul_eq_zero, or_iff_right a1.ne'] at h0
    obtain ⟨b1, b2, b3⟩ := (hg0' z).1 h0
    rcases hX₁U z hz b1 with b | b
    · exact b2 b
    · exact b3 b

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem ci_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e (closedBall 0 r) O) (U : Set ℂ) (hU : IsOpen U) (hUr : U ⊆ ball 0 r)
    (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (h₁ : charField e z₁ = 0) (h₁d : 0 < charDet e z₁) (h₂ : charField e z₂ = 0) (h₂d : charDet e z₂ < 0)
    (honly : ∀ z ∈ U, charField e z = 0 → z = z₁ ∨ z = z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ) (hσU : range σ ⊆ U)
    (hs : (0 < charTrace e z₁ ∧ 0 < charTrace e z₂ ∧ Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (charTrace e z₁ < 0 ∧ charTrace e z₂ < 0 ∧ Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ (e' : ℂ → V 1) (r' : ℝ), r < r' ∧ IsImmersedDisk H e' r' ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r')) ∧ MapsTo e' (closedBall 0 r) O ∧
      (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧ ∀ z ∈ U, charField e' z ≠ 0 := by
  have hSta : Sta H e ρ r O ρ e := ⟨he, hrρ, heO, id⟩
  have hV := contDiff_charField e he.1
  have hz12 : z₁ ≠ z₂ := by rintro rfl; linarith
  obtain ⟨s, hs1, γ, hγ, hγU, hγb, hγt, hs2, hs3⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ γ : ℝ → ℂ, (∀ t, HasDerivAt γ (sg s e (γ t)) t) ∧ (∀ t, γ t ∈ U) ∧
      Tendsto γ atBot (𝓝 z₁) ∧ Tendsto γ atTop (𝓝 z₂) ∧ 0 < s * charTrace e z₁ ∧ 0 < s * charTrace e z₂ := by
    rcases hs with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨1, Or.inl rfl, σ, fun t => by simpa [sg] using hσ t, fun t => hσU ⟨t, rfl⟩, c, d, by linarith, by linarith⟩
    · refine ⟨-1, Or.inr rfl, fun t => σ (-t), fun t => ?_, fun t => hσU ⟨-t, rfl⟩, d.comp tendsto_neg_atBot_atTop, c.comp tendsto_neg_atTop_atBot, by linarith, by linarith⟩
      exact HasDerivAt.scomp (g₁ := σ) (h := fun s : ℝ => -s) t (hσ (-t)) (hasDerivAt_neg t)
  have hs0 : s ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
  have hss : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  obtain ⟨Y, Φ, F, hY⟩ := cut_ex (sg_smooth s he.1) r (by linarith)
  have hYe : ∀ z ∈ U, Y z = sg s e z := fun z hz => (hY z (hUr hz)).eq_of_nhds
  have hY0 : ∀ z ∈ U, (Y z = 0 ↔ charField e z = 0) := fun z hz => by rw [hYe z hz]; simp [sg, hs0]
  have hd : ∀ z, fderiv ℝ (sg s e) z = s • fderiv ℝ (charField e) z := fun z => ((hV.differentiable (by simp) z).hasFDerivAt.const_smul s).fderiv
  have hdet : ∀ z ∈ U, LinearMap.det (fderiv ℝ Y z : ℂ →ₗ[ℝ] ℂ) = charDet e z := fun z hz => by
    rw [(hY z (hUr hz)).fderiv_eq, hd]
    change LinearMap.det (s • (fderiv ℝ (charField e) z : ℂ →ₗ[ℝ] ℂ)) = _
    rw [LinearMap.det_smul, Complex.finrank_real_complex, pow_two, hss, one_mul]; rfl
  have hdv : ∀ z ∈ U, dv Y z = s * charTrace e z := fun z hz => by
    rw [← trace_eq_dv, (hY z (hUr hz)).fderiv_eq, hd]
    change LinearMap.trace ℝ ℂ (s • (fderiv ℝ (charField e) z : ℂ →ₗ[ℝ] ℂ)) = _
    rw [map_smul]; rfl
  have hγΦ : ∀ t, γ t = Φ t (γ 0) := F.uniq fun t => by rw [hYe _ (hγU t)]; exact hγ t
  have hγ0 : Y (γ 0) ≠ 0 := fun h0 => by
    have h1 : ∀ t, γ t = γ 0 := fun t => by rw [hγΦ, F.fix h0]
    have h2 : γ = fun _ => γ 0 := funext h1
    rw [h2] at hγb hγt
    exact hz12 ((tendsto_nhds_unique hγb tendsto_const_nhds).trans (tendsto_nhds_unique tendsto_const_nhds hγt))
  obtain ⟨t', e₂, h1, h2, h3⟩ := cancel_im hH hr hO hSta hs1 F hY hU hUr hz₁ hz₂ (y := γ 0) ((hY0 z₁ hz₁).2 h₁) (by rw [hdet z₁ hz₁]; exact h₁d) (by rw [hdv z₁ hz₁]; exact hs2)
    ((hY0 z₂ hz₂).2 h₂) (by rw [hdet z₂ hz₂]; exact h₂d) (by rw [hdv z₂ hz₂]; exact hs3) (fun z hz h0 => honly z hz ((hY0 z hz).1 h0))
    ⟨hγ0, (hγb.comp tendsto_neg_atTop_atBot).congr fun t => hγΦ (-t), hγt.congr hγΦ⟩ (fun t => by rw [← hγΦ]; exact hγU t)
  exact ⟨e₂, t', h1.rs, h1.im, h1.inj, h1.mo, h2, fun z hz h0 => h3 z hz (by simp only [sg]; rw [h0, smul_zero])⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e (closedBall 0 r) O) (U : Set ℂ) (hU : IsOpen U) (hUr : U ⊆ ball 0 r)
    (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (h₁ : charField e z₁ = 0) (h₁d : 0 < charDet e z₁) (h₂ : charField e z₂ = 0) (h₂d : charDet e z₂ < 0)
    (honly : ∀ z ∈ U, charField e z = 0 → z = z₁ ∨ z = z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ) (hσU : range σ ⊆ U)
    (hs : (0 < charTrace e z₁ ∧ 0 < charTrace e z₂ ∧ Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (charTrace e z₁ < 0 ∧ charTrace e z₂ < 0 ∧ Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ (e' : ℂ → V 1) (r' : ℝ), r < r' ∧ IsImmersedDisk H e' r' ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r')) ∧ MapsTo e' (closedBall 0 r) O ∧
      (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧ ∀ z ∈ U, charField e' z ≠ 0 :=
  ci_aux H hH e ρ r he hr hrρ O hO heO U hU hUr z₁ z₂ hz₁ hz₂ h₁ h₁d h₂ h₂d honly σ hσ hσU hs

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Cancelling two zeros of the characteristic field of an immersed disk. Let `e` immerse the disk of radius `ρ` into a strictly star-shaped level, `1 < r < ρ`, `e` map the closed
ball of radius `r` into the open set `O`, and `U` an open subset of the ball of radius `r` in which `z₁`, with positive determinant, and `z₂`, with negative determinant, are
the only zeros. Suppose the traces at both zeros are positive and an integral curve in `U` runs from `z₁` to `z₂`, or both are negative and it runs from `z₂` to `z₁`. Then
there is an immersed disk of a radius `r' > r`, equal to `e` off `U`, still mapping into `O`, and injective if `e` is, whose characteristic field has no zeros in `U`. -/
theorem exists_immersedDisk_cancel_source_saddle (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ r : ℝ) (he : IsImmersedDisk H e ρ) (hr : 1 < r) (hrρ : r < ρ)
    (O : Set (V 1)) (hO : IsOpen O) (heO : MapsTo e (closedBall 0 r) O) (U : Set ℂ) (hU : IsOpen U) (hUr : U ⊆ ball 0 r)
    (z₁ z₂ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (h₁ : charField e z₁ = 0) (h₁d : 0 < charDet e z₁) (h₂ : charField e z₂ = 0) (h₂d : charDet e z₂ < 0)
    (honly : ∀ z ∈ U, charField e z = 0 → z = z₁ ∨ z = z₂) (σ : ℝ → ℂ) (hσ : IsCharCurve e σ) (hσU : range σ ⊆ U)
    (hs : (0 < charTrace e z₁ ∧ 0 < charTrace e z₂ ∧ Tendsto σ atBot (𝓝 z₁) ∧ Tendsto σ atTop (𝓝 z₂)) ∨
      (charTrace e z₁ < 0 ∧ charTrace e z₂ < 0 ∧ Tendsto σ atBot (𝓝 z₂) ∧ Tendsto σ atTop (𝓝 z₁))) :
    ∃ (e' : ℂ → V 1) (r' : ℝ), r < r' ∧ IsImmersedDisk H e' r' ∧ (InjOn e (ball 0 ρ) → InjOn e' (ball 0 r')) ∧ MapsTo e' (closedBall 0 r) O ∧
      (∀ z ∉ U, e' =ᶠ[𝓝 z] e) ∧ ∀ z ∈ U, charField e' z ≠ 0 := by
  first
  | exact _root_.solution H hH e ρ r he hr hrρ O hO heO U hU hUr z₁ z₂ hz₁ hz₂ h₁ h₁d h₂ h₂d honly σ hσ hσU hs
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
