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
import Theorems.Thm_FiniteEnergyPlane_exists_pos_div_smul_neg
import Theorems.Thm_FiniteEnergyPlane_exists_exact_change_closed_curve_leaf
import Theorems.Thm_FiniteEnergyPlane_closedOrbit_attracts_or_repels_inside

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

private theorem CF.weight {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} (F : CF X Φ) {A : Set ℂ} (hA : IsCompact A) (hAi : ∀ t ≥ 0, ∀ x ∈ A, Φ t x ∈ A) (h : ∀ x ∈ A, ∃ t > 0, F.J t x < 1) :
    ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧ ∀ z ∈ A, dv (fun z => W z • X z) z < 0 :=
  exists_pos_div_smul_neg X F.Xs F.sup Φ F.zero F.d A hA hAi fun x hx => by
    obtain ⟨t, h1, h2⟩ := h x hx
    exact ⟨t, h1, by rw [F.J_det']; exact h2⟩

private theorem loop_leaf {Z : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t)
    (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n) (hc' : ∀ t, deriv c t ≠ 0)
    (h0 : ∫ t in (0 : ℝ)..1, om (Z (c t)) (deriv c t) = 0)
    (hT : ∀ t, om (Z (c t)) (deriv c t) = 0 → ∃ μ : ℝ, 0 < μ ∧ Z (c t) = μ • deriv c t)
    {ε : ℝ} (hε : 0 < ε) (hosc : ∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, om (Z (c t)) (deriv c t)| < ε)
    {N : Set ℂ} (hN : IsOpen N) (hcN : range c ⊆ N) {Ω O : Set ℂ} (hI : Ins (range c) Ω O) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ N ∧ (∀ z, |h z| < 8 * ε) ∧
      (∀ t, ∃ μ : ℝ, 0 < μ ∧ Z (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
      ∀ z ∈ Ω, z ∈ tsupport h → Z z + (⟨dt h z, -ds h z⟩ : ℂ) ≠ 0 :=
  exists_exact_change_closed_curve_leaf Z hZ c hc hp hi hc' h0 hT ε hε hosc N hN hcN Ω hI.o hI.c hI.b hI.fr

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

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- One-variable computation: a density that decreases in `s`, along a steep graph pushed down by `k κ`. -/
private theorem push_int {ρ ρs : ℝ × ℝ → ℝ} (hρ : Continuous ρ) (hρs : Continuous ρs) (hd : ∀ s y, HasDerivAt (fun s => ρ (s, y)) (ρs (s, y)) s)
    {σ d : ℝ} (hσ : 0 < σ) (hd0 : 0 < d) (hneg : ∀ s y, |s| ≤ 2 * σ → |y| ≤ d → ρs (s, y) < 0)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (hκσ : ∀ s, σ ≤ |s| → κ s = 0) (hκp : 0 < κ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ > 0, k₀ < d / 2 ∧ ∃ ys > 0, ys < d / 2 ∧ ∃ b > 0, ∀ l m y₁ y₂ : ℝ, 0 < l → 0 < y₁ → y₁ < y₂ → y₂ < ys → l * y₁ + m = -(2 * σ) → l * y₂ + m = 2 * σ →
      (∀ k ∈ Icc 0 k₀, ∀ y ∈ Icc y₁ y₂, |∫ v in y₁..y, ρ (l * v + m, v - k * κ (l * v + m)) * (1 - k * (deriv κ (l * v + m) * l))| < ε) ∧
      ∫ v in y₁..y₂, ρ (l * v + m, v - k₀ * κ (l * v + m)) * (1 - k₀ * (deriv κ (l * v + m) * l)) ≤ -b := by
  -- the primitive in `y` and its derivative in `s`
  set R : ℝ × ℝ → ℝ := fun p => ∫ η in (0 : ℝ)..p.2, ρ (p.1, η) with hR
  set Rs : ℝ × ℝ → ℝ := fun p => ∫ η in (0 : ℝ)..p.2, ρs (p.1, η) with hRs
  have hRc : Continuous R := by
    have : Continuous (Function.uncurry fun (p : ℝ × ℝ) (η : ℝ) => ρ (p.1, η)) := hρ.comp (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous this continuous_snd
  have hRsc : Continuous Rs := by
    have : Continuous (Function.uncurry fun (p : ℝ × ℝ) (η : ℝ) => ρs (p.1, η)) := hρs.comp (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous this continuous_snd
  have hR2 : ∀ s y, HasDerivAt (fun y => R (s, y)) (ρ (s, y)) y := fun s y => by
    have hc : Continuous fun η => ρ (s, η) := hρ.comp (by fun_prop)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hR1 : ∀ s y, HasDerivAt (fun s => R (s, y)) (Rs (s, y)) s := fun s y => by
    have hc : ∀ s, Continuous fun η => ρ (s, η) := fun s => hρ.comp (by fun_prop)
    have hc' : Continuous fun η => ρs (s, η) := hρs.comp (by fun_prop)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod (isCompact_uIcc (a := (0 : ℝ)) (b := y))).exists_bound_of_continuousOn hρs.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s η => ρ (s, η)) (F' := fun s η => ρs (s, η)) (bound := fun _ => C)
      (s := Icc (s - 1) (s + 1)) (Icc_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
      ((hc s).intervalIntegrable _ _) hc'.aestronglyMeasurable ?_ (by simp) ?_).2
    · exact Eventually.of_forall fun η hη x hx => hC (x, η) ⟨hx, uIoc_subset_uIcc hη⟩
    · exact Eventually.of_forall fun η _ x _ => hd x η
  have hRF : ∀ p, HasFDerivAt R ((Rs p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (ρ p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := fun p : ℝ × ℝ => (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := fun s y => R (s, y))
      (f₁ := fun s y => (Rs (s, y)) • ContinuousLinearMap.id ℝ ℝ) (f₂ := fun s y => (ρ (s, y)) • ContinuousLinearMap.id ℝ ℝ)
      (Eventually.of_forall fun q => (hR1 q.1 q.2).hasFDerivAt.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry]))
      (Eventually.of_forall fun q => (hR2 q.1 q.2).hasFDerivAt.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry]))
      (hRsc.smul continuous_const).continuousAt (hρ.smul continuous_const).continuousAt).hasFDerivAt
    intro p
    refine (h p).congr_fderiv ?_
    ext <;> simp [Function.HasUncurry.uncurry]
  -- along the curve
  have hcurve : ∀ l m k v, HasDerivAt (fun v => R (l * v + m, v - k * κ (l * v + m)))
      (Rs (l * v + m, v - k * κ (l * v + m)) * l + ρ (l * v + m, v - k * κ (l * v + m)) * (1 - k * (deriv κ (l * v + m) * l))) v := fun l m k v => by
    have a1 : HasDerivAt (fun v : ℝ => l * v + m) l v := by simpa using ((hasDerivAt_id v).const_mul l).add_const m
    have a2 : HasDerivAt (fun v : ℝ => v - k * κ (l * v + m)) (1 - k * (deriv κ (l * v + m) * l)) v :=
      (hasDerivAt_id' v).sub ((((hκ.differentiable (by simp) _).hasDerivAt).comp v a1).const_mul k)
    exact ((hRF _).comp_hasDerivAt v (a1.prodMk a2)).congr_deriv (by simp)
  have hκc := hκ.continuous
  have hκc' : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
  have hint : ∀ l m k y₁ y, ∫ v in y₁..y, ρ (l * v + m, v - k * κ (l * v + m)) * (1 - k * (deriv κ (l * v + m) * l)) =
      R (l * y + m, y - k * κ (l * y + m)) - R (l * y₁ + m, y₁ - k * κ (l * y₁ + m)) - ∫ v in y₁..y, Rs (l * v + m, v - k * κ (l * v + m)) * l := by
    intro l m k y₁ y
    have c1 : Continuous fun v => ρ (l * v + m, v - k * κ (l * v + m)) * (1 - k * (deriv κ (l * v + m) * l)) := by fun_prop
    have c2 : Continuous fun v => Rs (l * v + m, v - k * κ (l * v + m)) * l := by fun_prop
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hcurve l m k v) ((c2.add c1).intervalIntegrable y₁ y)
    rw [intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _)] at h1
    linarith
  -- bounds
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -(2 * σ)) (b := 2 * σ)).prod (isCompact_Icc (a := -d) (b := d))).exists_bound_of_continuousOn (hρ.norm.add hρs.norm).continuousOn
  have hCb : ∀ s y, |s| ≤ 2 * σ → |y| ≤ d → |ρ (s, y)| ≤ C ∧ |ρs (s, y)| ≤ C := fun s y hs hy => by
    have := hC (s, y) ⟨abs_le.1 hs, abs_le.1 hy⟩
    have this : |ρ (s, y)| + |ρs (s, y)| ≤ C := (le_abs_self _).trans this
    constructor <;> linarith [abs_nonneg (ρ (s, y)), abs_nonneg (ρs (s, y))]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCb 0 0 (by simpa using hσ.le) (by simpa using hd0.le)).1
  have hRb : ∀ s y, |s| ≤ 2 * σ → |y| ≤ d → |R (s, y)| ≤ C * |y| ∧ |Rs (s, y)| ≤ C * |y| := fun s y hs hy => by
    have hη : ∀ η ∈ uIoc 0 y, |η| ≤ d := fun η hη => by
      rcases le_total 0 y with h | h
      · rw [uIoc_of_le h] at hη; rw [abs_of_pos hη.1]; rw [abs_of_nonneg h] at hy; linarith [hη.2]
      · rw [uIoc_of_ge h] at hη; rw [abs_of_nonpos hη.2]; rw [abs_of_nonpos h] at hy; linarith [hη.1]
    constructor
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (f := fun η => ρ (s, η)) (C := C) (fun η h => (hCb s η hs (hη η h)).1)
      simpa using this
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (f := fun η => ρs (s, η)) (C := C) (fun η h => (hCb s η hs (hη η h)).2)
      simpa using this
  -- the choice of the size of the push
  obtain ⟨k₀, hk₀, hk₀d, hk₀ε⟩ : ∃ k₀ > 0, k₀ < d / 2 ∧ C * k₀ * (2 + 4 * σ) < ε / 2 := by
    refine ⟨min (d / 4) (ε / (4 * (C + 1) * (2 + 4 * σ))), lt_min (by linarith) (by positivity), (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h1 := min_le_right (d / 4) (ε / (4 * (C + 1) * (2 + 4 * σ)))
    rw [le_div_iff₀ (by positivity)] at h1
    set k := min (d / 4) (ε / (4 * (C + 1) * (2 + 4 * σ)))
    have h2 : 0 ≤ k := (lt_min (by linarith) (by positivity)).le
    nlinarith [mul_nonneg h2 (by linarith : 0 ≤ 2 + 4 * σ)]
  -- the limit value
  have hanti : ∀ s, |s| ≤ 2 * σ → ∀ y y', |y| ≤ d → |y'| ≤ d → y ≤ y' → Rs (s, y') ≤ Rs (s, y) := fun s hs y y' hy hy' hyy => by
    have hc : Continuous fun η => ρs (s, η) := hρs.comp (by fun_prop)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 y) (hc.intervalIntegrable y y')
    have h2 : ∫ η in y..y', ρs (s, η) ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun η => -ρs (s, η)) hyy fun η hη => by
        have := hneg s η hs (abs_le.2 ⟨by linarith [(abs_le.1 hy).1, hη.1], by linarith [(abs_le.1 hy').2, hη.2]⟩)
        linarith
      rw [intervalIntegral.integral_neg] at this; linarith
    simp only [hRs]; linarith
  set g : ℝ → ℝ := fun y => ∫ s in (-(2 * σ))..(2 * σ), Rs (s, y - k₀ * κ s) with hg
  have hgc : Continuous g := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y s => Rs (s, y - k₀ * κ s)) ?_ _ _
    exact hRsc.comp (by fun_prop)
  have hg0 : 0 < g 0 := by
    have hcs : Continuous fun s => Rs (s, 0 - k₀ * κ s) := hRsc.comp (by fun_prop)
    have hab : ∀ s, |0 - k₀ * κ s| ≤ d := fun s => by
      rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hk₀.le (hκ0 s))]
      nlinarith [hκ1 s, hκ0 s]
    have h00 : ∀ s, Rs (s, 0) = 0 := fun s => by simp [hRs]
    refine intervalIntegral.integral_pos (by linarith) hcs.continuousOn (fun s hs => ?_) ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    · have := hanti s (abs_le.2 ⟨hs.1.le, hs.2⟩) (0 - k₀ * κ s) 0 (hab s) (by simpa using hd0.le) (by nlinarith [hκ0 s])
      rwa [h00] at this
    · have hc : Continuous fun η => ρs (0, η) := hρs.comp (by fun_prop)
      have hlt : 0 - k₀ * κ 0 < 0 := by nlinarith
      have h1 : 0 < ∫ η in (0 - k₀ * κ 0)..0, -ρs (0, η) := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.neg.intervalIntegrable _ _) (fun η hη => ?_) hlt
        have := hneg 0 η (by simpa using hσ.le) (abs_le.2 ⟨by linarith [(abs_le.1 (hab 0)).1, hη.1], by linarith [hη.2]⟩)
        linarith
      rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm] at h1
      exact h1
  -- the choice of the interval
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), g 0 / 2 < g y ∧ C * |y| * (2 + 4 * σ) < min (ε / 2) (g 0 / 4) := by
    refine (hgc.continuousAt.eventually (lt_mem_nhds (by linarith))).and ?_
    have : Continuous fun y : ℝ => C * |y| * (2 + 4 * σ) := by fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (by simpa using ⟨hε, hg0⟩))
  obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨k₀, hk₀, hk₀d, min e (d / 2) / 2, by positivity, ?_, g 0 / 4, by linarith, ?_⟩
  · linarith [min_le_right e (d / 2)]
  intro l m y₁ y₂ hl hy₁ h12 h2 e1 e2
  have hy2e : y₂ < e := by linarith [min_le_left e (d / 2), lt_min he (half_pos hd0)]
  have hy2d : y₂ < d / 2 := by linarith [min_le_right e (d / 2), lt_min he (half_pos hd0)]
  obtain ⟨h3, h4⟩ := H (y := y₂) (by rw [Real.dist_eq, sub_zero, abs_of_pos (hy₁.trans h12)]; exact hy2e)
  rw [abs_of_pos (hy₁.trans h12)] at h4
  have h5 := h4.trans_le (min_le_left _ _)
  have h6 := h4.trans_le (min_le_right _ _)
  have hsb : ∀ v ∈ Icc y₁ y₂, |l * v + m| ≤ 2 * σ := fun v hv => abs_le.2 ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hYb : ∀ k ∈ Icc 0 k₀, ∀ v ∈ Icc y₁ y₂, |v - k * κ (l * v + m)| ≤ y₂ + k₀ := fun k hk v hv => by
    have h7 : k * κ (l * v + m) ≤ k₀ := by nlinarith [hk.1, hk.2, hκ0 (l * v + m), hκ1 (l * v + m)]
    have h8 : 0 ≤ k * κ (l * v + m) := mul_nonneg hk.1 (hκ0 _)
    exact abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  constructor
  · intro k hk y hy
    rw [hint]
    have b1 := (hRb _ _ (hsb y hy) ((hYb k hk y hy).trans (by linarith))).1
    have b2 := (hRb _ _ (hsb y₁ ⟨le_rfl, h12.le⟩) ((hYb k hk y₁ ⟨le_rfl, h12.le⟩).trans (by linarith))).1
    have b3 : |∫ v in y₁..y, Rs (l * v + m, v - k * κ (l * v + m)) * l| ≤ C * (y₂ + k₀) * (4 * σ) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₁) (b := y) (f := fun v => Rs (l * v + m, v - k * κ (l * v + m)) * l) (C := C * (y₂ + k₀) * l) (fun v hv => by
        rw [uIoc_of_le hy.1] at hv
        have hv' : v ∈ Icc y₁ y₂ := ⟨hv.1.le, hv.2.trans hy.2⟩
        have := (hRb _ _ (hsb v hv') ((hYb k hk v hv').trans (by linarith))).2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl]
        exact mul_le_mul_of_nonneg_right (this.trans (mul_le_mul_of_nonneg_left (hYb k hk v hv') hC0)) hl.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - y₁)] at this
      refine this.trans ?_
      have h9 : l * (y - y₁) ≤ 4 * σ := by nlinarith [hy.2]
      have h10 : 0 ≤ C * (y₂ + k₀) := mul_nonneg hC0 (by linarith)
      calc _ = C * (y₂ + k₀) * (l * (y - y₁)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h9 h10
    have b1' := b1.trans (mul_le_mul_of_nonneg_left (hYb k hk y hy) hC0)
    have b2' := b2.trans (mul_le_mul_of_nonneg_left (hYb k hk y₁ ⟨le_rfl, h12.le⟩) hC0)
    have t : C * (y₂ + k₀) + C * (y₂ + k₀) + C * (y₂ + k₀) * (4 * σ) < ε := by
      have : C * (y₂ + k₀) + C * (y₂ + k₀) + C * (y₂ + k₀) * (4 * σ) = C * y₂ * (2 + 4 * σ) + C * k₀ * (2 + 4 * σ) := by ring
      linarith
    rw [abs_lt]
    obtain ⟨p1, p2⟩ := abs_le.1 b1'
    obtain ⟨p3, p4⟩ := abs_le.1 b2'
    obtain ⟨p5, p6⟩ := abs_le.1 b3
    constructor <;> linarith
  · rw [hint, e1, e2, hκσ (2 * σ) (by rw [abs_of_pos (by linarith)]; linarith), hκσ (-(2 * σ)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), mul_zero, sub_zero, sub_zero]
    have b1 := (abs_le.1 (hRb (2 * σ) y₂ (by rw [abs_of_pos (by linarith)]) (by rw [abs_of_pos (hy₁.trans h12)]; linarith)).1).2
    have b2 := (abs_le.1 (hRb (-(2 * σ)) y₁ (by rw [abs_neg, abs_of_pos (by linarith)]) (by rw [abs_of_pos hy₁]; linarith)).1).1
    rw [abs_of_pos (hy₁.trans h12)] at b1
    rw [abs_of_pos hy₁] at b2
    have b3 : g y₂ ≤ ∫ v in y₁..y₂, Rs (l * v + m, v - k₀ * κ (l * v + m)) * l := by
      have hsub : ∫ v in y₁..y₂, Rs (l * v + m, y₂ - k₀ * κ (l * v + m)) * l = g y₂ := by
        have := intervalIntegral.integral_comp_mul_deriv (a := y₁) (b := y₂) (f := fun v => l * v + m) (f' := fun _ => l) (g := fun s => Rs (s, y₂ - k₀ * κ s))
          (fun v _ => by simpa using ((hasDerivAt_id v).const_mul l).add_const m) continuousOn_const (hRsc.comp (by fun_prop))
        rw [e1, e2] at this
        exact this
      rw [← hsub]
      refine intervalIntegral.integral_mono_on h12.le (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun v hv => ?_
      refine mul_le_mul_of_nonneg_right (hanti _ (hsb v hv) _ _ ((hYb k₀ ⟨hk₀.le, le_rfl⟩ v hv).trans (by linarith)) ?_ (by linarith [hv.2])) hl.le
      exact (hYb k₀ ⟨hk₀.le, le_rfl⟩ y₂ ⟨h12.le, le_rfl⟩ |> fun _ => by
        have h7 : k₀ * κ (l * v + m) ≤ k₀ := by nlinarith [hκ0 (l * v + m), hκ1 (l * v + m)]
        have h8 : 0 ≤ k₀ * κ (l * v + m) := mul_nonneg hk₀.le (hκ0 _)
        exact abs_le.2 ⟨by linarith, by linarith⟩)
    have b4 : C * y₂ + C * y₁ ≤ C * y₂ * (2 + 4 * σ) := by nlinarith [mul_nonneg hC0 (by linarith : 0 ≤ y₂ - y₁), mul_nonneg (mul_nonneg hC0 (hy₁.trans h12).le) hσ.le]
    linarith

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- A transversal that no orbit meets twice. -/
private structure Strip (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ) (Q : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  tr : ∀ u, |u| < δ → 0 < trv X Q u
  inj : ∀ s u u', |u| < δ → |u'| < δ → Φ s (sec X Q u) = sec X Q u' → s = 0 ∧ u = u'

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {Q : ℂ} {δ : ℝ}

private theorem E_injOn (F : CF X Φ) (h : Strip X Φ Q δ) {p q : ℝ × ℝ} (hp : |p.2| < δ) (hq : |q.2| < δ) (he : F.E Q p = F.E Q q) : p = q := by
  have h1 : Φ (p.1 - q.1) (sec X Q p.2) = sec X Q q.2 := F.eq_iff.1 he
  obtain ⟨h2, h3⟩ := h.inj _ _ _ hp hq h1
  exact Prod.ext (by linarith) h3

/-- Smooth coordinates on the strip. -/
private theorem strip_chart (F : CF X Φ) (h : Strip X Φ Q δ) : ∃ G : ℂ → ℝ × ℝ, IsOpen (F.E Q '' {q | |q.2| < δ}) ∧
    ContDiffOn ℝ ∞ G (F.E Q '' {q | |q.2| < δ}) ∧ ∀ q : ℝ × ℝ, |q.2| < δ → G (F.E Q q) = q := by
  classical
  have ho : IsOpen {q : ℝ × ℝ | |q.2| < δ} := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  let G : ℂ → ℝ × ℝ := fun z => if hz : ∃ q : ℝ × ℝ, |q.2| < δ ∧ F.E Q q = z then hz.choose else 0
  have hG : ∀ q : ℝ × ℝ, |q.2| < δ → G (F.E Q q) = q := fun q hq => by
    have hz : ∃ p : ℝ × ℝ, |p.2| < δ ∧ F.E Q p = F.E Q q := ⟨q, hq, rfl⟩
    have h1 : G (F.E Q q) = hz.choose := dif_pos hz
    rw [h1]; exact F.E_injOn h hz.choose_spec.1 hq hz.choose_spec.2
  have key : ∀ q : ℝ × ℝ, |q.2| < δ → ∃ G' : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ G' (F.E Q q) ∧ ∀ᶠ z in 𝓝 (F.E Q q), |(G' z).2| < δ ∧ F.E Q (G' z) = z := fun q hq => by
    obtain ⟨G', h1, h2, h3⟩ := loc_inv (F.E_smooth Q) (F.E_inj (q := q) (h.tr _ hq).ne')
    refine ⟨G', h1, Eventually.and ?_ h3⟩
    exact h1.continuousAt.eventually (by rw [h2]; exact ho.mem_nhds hq)
  refine ⟨G, isOpen_iff_mem_nhds.2 ?_, ?_, hG⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨G', -, h2⟩ := key q hq
    filter_upwards [h2] with z hz using ⟨G' z, hz.1, hz.2⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨G', h1, h2⟩ := key q hq
    refine ContDiffAt.contDiffWithinAt (h1.congr_of_eventuallyEq ?_)
    filter_upwards [h2] with z hz
    conv_lhs => rw [← hz.2]
    exact hG _ hz.1

/-- A flow that pushes the strip downwards. -/
private theorem push_flow (F : CF X Φ) (h : Strip X Φ Q δ) {κ β : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hβ : ContDiff ℝ ∞ β) {σ d : ℝ}
    (hκσ : ∀ s, σ ≤ |s| → κ s = 0) (hβd : ∀ y, d ≤ |y| → β y = 0) (hd : d < δ) :
    ∃ (V : ℂ → ℂ) (Ψ : ℝ → ℂ → ℂ), CF V Ψ ∧
      (∀ k ≥ 0, ∀ s y, (∀ v ∈ Icc (y - k * κ s) y, β v = 1 ∧ |v| < δ) → 0 ≤ κ s → Ψ k (F.E Q (s, y)) = F.E Q (s, y - k * κ s)) ∧
      (∀ k s y, |y| < δ → κ s * β y = 0 → Ψ k (F.E Q (s, y)) = F.E Q (s, y)) ∧
      (∀ k, ∀ z ∉ F.E Q '' {q | |q.2| < δ}, Ψ k z = z) ∧ ∀ k z, X z = 0 → Ψ k z = z := by
  classical
  obtain ⟨G, ho, hG, hGE⟩ := F.strip_chart h
  set S := F.E Q '' {q | |q.2| < δ} with hS
  have hE := F.E_smooth Q
  have hEc := hE.continuous
  let V : ℂ → ℂ := fun z => if z ∈ S then (-(κ (G z).1 * β (G z).2)) • fderiv ℝ (F.E Q) (G z) (0, 1) else 0
  have hVE : ∀ q : ℝ × ℝ, |q.2| < δ → V (F.E Q q) = (-(κ q.1 * β q.2)) • fderiv ℝ (F.E Q) q (0, 1) := fun q hq => by
    have h1 : F.E Q q ∈ S := ⟨q, hq, rfl⟩
    simp only [V, if_pos h1, hGE q hq]
  set K := F.E Q '' (Icc (-σ) σ ×ˢ Icc (-d) d) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hEc
  have hKS : K ⊆ S := image_mono fun q hq => (abs_le.2 hq.2).trans_lt hd
  have hV0 : ∀ z ∉ K, V z = 0 := fun z hz => by
    by_cases h1 : z ∈ S
    · obtain ⟨q, hq, rfl⟩ := h1
      rw [hVE q hq]
      by_cases h2 : |q.1| ≤ σ
      · by_cases h3 : |q.2| ≤ d
        · exact absurd ⟨q, ⟨abs_le.1 h2, abs_le.1 h3⟩, rfl⟩ hz
        · rw [hβd _ (not_le.1 h3).le]; simp
      · rw [hκσ _ (not_le.1 h2).le]; simp
    · simp only [V, if_neg h1]
  have hVs : ContDiff ℝ ∞ V := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S
    · have hGz : ContDiffAt ℝ ∞ G z := hG.contDiffAt (ho.mem_nhds hz)
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (-(κ q.1 * β q.2)) • fderiv ℝ (F.E Q) q (0, 1) :=
        ((hκ.comp contDiff_fst).mul (hβ.comp contDiff_snd)).neg.smul ((hE.fderiv_right (by simp)).clm_apply contDiff_const)
      refine (h1.contDiffAt.comp z hGz).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hz] with w hw
      simp only [V, if_pos hw, Function.comp]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h1 => hz (hKS h1)] with w hw using hV0 w hw
  have hVK : HasCompactSupport V := HasCompactSupport.intro hKc hV0
  obtain ⟨Ψ, FV⟩ := CF.exists hVs hVK
  refine ⟨V, Ψ, FV, fun k hk s y hy hκs => ?_, fun k s y hy h0 => FV.fix (by rw [hVE (s, y) hy]; simp [h0]) k, fun k z hz => FV.fix (hV0 z fun h1 => hz (hKS h1)) k, fun k z hz => FV.fix ?_ k⟩
  · have hσ : ∀ t ∈ Icc 0 k, HasDerivAt (fun t : ℝ => F.E Q (s, y - t * κ s)) (V (F.E Q (s, y - t * κ s))) t := fun t ht => by
      have hv : y - t * κ s ∈ Icc (y - k * κ s) y := ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
      obtain ⟨h1, h2⟩ := hy _ hv
      rw [hVE (s, y - t * κ s) h2, h1, mul_one]
      have a1 : HasDerivAt (fun t : ℝ => ((s, y - t * κ s) : ℝ × ℝ)) (0, -κ s) t := by
        refine (hasDerivAt_const _ _).prodMk ?_
        simpa using ((hasDerivAt_id t).mul_const (κ s)).const_sub y
      have a2 := ((hE.differentiable (by simp) (s, y - t * κ s)).hasFDerivAt).comp_hasDerivAt t a1
      refine a2.congr_deriv ?_
      rw [← map_smul]; congr 1; ext <;> simp
    have h2 := FV.uniqOn hk (fun t ht => (hσ t ht).continuousAt.continuousWithinAt) (fun t ht => (hσ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) k ⟨hk, le_rfl⟩
    simp only [zero_mul, sub_zero] at h2
    exact h2.symm
  · refine hV0 z fun h1 => ?_
    obtain ⟨q, hq, rfl⟩ := hKS h1
    have h2 : X (sec X Q q.2) ≠ 0 := fun h3 => by
      have := h.tr _ hq; simp [trv, h3, om] at this
    exact F.ne_zero h2 q.1 hz

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {a Q : ℂ} {c₀ : ℝ → ℂ} {D : Set ℂ} {δ : ℝ}

/-- A loop around the source that crosses the thin side of the strip as a steep increasing graph. -/
private theorem graph_loop (F : CF X Φ) (h : Cir X Φ a c₀ D) (hS : Strip X Φ Q δ)
    (hpos : ∀ u, 0 < u → u < δ → Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 a))
    (hnon : ∀ u, -δ < u → u ≤ 0 → ¬ Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 a))
    (hfar : ∀ T, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ t ≤ T, Φ (-t) (sec X Q u) ∉ range c₀)
    {σ d ys ν : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hdδ : d < δ) (hys : 0 < ys) (hysd : ys < d) :
    ∃ (u ϑ : ℝ → ℝ) (y₁ y₂ l m : ℝ), ContDiff ℝ ∞ u ∧ (∀ θ, u (θ + 1) = u θ) ∧ (∀ θ, ν ≤ u θ) ∧ 0 < y₁ ∧ y₁ < y₂ ∧ y₂ < ys ∧ 0 < l ∧
      l * y₁ + m = -(2 * σ) ∧ l * y₂ + m = 2 * σ ∧ ContDiffOn ℝ ∞ ϑ (Ioo 0 δ) ∧ (∀ y ∈ Ioo 0 δ, 0 < deriv ϑ y) ∧
      (∀ y ∈ Icc y₁ y₂, F.P c₀ (u (ϑ y), ϑ y) = F.E Q (l * y + m, y)) ∧
      (∀ θ, (∃ y ∈ Icc y₁ y₂, c₀ (ϑ y) = c₀ θ) ∨ F.P c₀ (u θ, θ) ∉ F.E Q '' {q | |q.2| < δ} ∨
        ∃ s y, |y| < δ ∧ F.P c₀ (u θ, θ) = F.E Q (s, y) ∧ (2 * σ ≤ |s| ∨ d ≤ |y|)) ∧
      ∀ y ∈ Ioo 0 δ, ∀ y' ∈ Ioo 0 δ, c₀ (ϑ y) = c₀ (ϑ y') → y = y' := by
  classical
  have hIδ : ∀ y ∈ Ioo 0 δ, |y| < δ := fun y hy => by rw [abs_of_pos hy.1]; exact hy.2
  have hXs : ∀ y ∈ Ioo 0 δ, X (sec X Q y) ≠ 0 := fun y hy h3 => by
    have := hS.tr _ (hIδ y hy); simp [trv, h3, om] at this
  obtain ⟨τ, ϑ, hτ, hϑ, hP⟩ := F.P_lift h (g := sec X Q) (α := 0) (β := δ) (sec_smooth X Q).contDiffOn (fun y hy => hpos y hy.1 hy.2)
    (fun y hy he => hXs y hy (by rw [he, h.z]))
  have hoI : IsOpen (Ioo (0 : ℝ) δ) := isOpen_Ioo
  have hcE : ∀ y ∈ Ioo 0 δ, c₀ (ϑ y) = F.E Q (-τ y, y) := fun y hy => by
    have := hP y hy
    simp only [P] at this
    simp only [E]; rw [← this, F.back]
  have hτfar : ∀ T, ∃ r > 0, r < ys ∧ ∀ y, 0 < y → y < r → T < τ y := fun T => by
    obtain ⟨r, hr, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hfar T)
    have hr0 : (0 : ℝ) < r := hr
    refine ⟨min r ys / 2, by positivity, by linarith [min_le_right r ys], fun y h1 h2 => ?_⟩
    by_contra hcon
    push Not at hcon
    have h3 : y < r := by linarith [min_le_left r ys, lt_min hr0 hys]
    have h4 : y < δ := by linarith [min_le_right r ys, lt_min hr0 hys]
    exact H ⟨h1, h3⟩ (τ y) hcon ⟨ϑ y, hcE y ⟨h1, h4⟩⟩
  -- the constants
  obtain ⟨r, hr, hrys, hr'⟩ := hτfar (ν + 3 * σ)
  set y₂ := r / 2 with hy₂
  obtain ⟨N₀, hN₀ν, hN₀⟩ : ∃ N₀, ν ≤ N₀ ∧ ∀ y ∈ Icc y₂ d, τ y + 2 * σ ≤ N₀ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := y₂) (b := d)).exists_bound_of_continuousOn (hτ.continuousOn.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    refine ⟨max ν (C + 2 * σ), le_max_left _ _, fun y hy => (le_trans ?_ (le_max_right _ _))⟩
    have := (le_abs_self _).trans (hC y hy); linarith
  obtain ⟨r₁, hr₁, -, hr₁'⟩ := hτfar (N₀ + 2 * σ)
  set y₁ := min r₁ y₂ / 2 with hy₁
  have hy₁0 : 0 < y₁ := by have := lt_min hr₁ (half_pos hr); positivity
  have hy₁r : y₁ < r₁ := by linarith [min_le_left r₁ y₂]
  have hy₁₂ : y₁ < y₂ := by linarith [min_le_right r₁ y₂]
  set l := 4 * σ / (y₂ - y₁) with hl
  have hl0 : 0 < l := div_pos (by linarith) (by linarith)
  have hle : l * (y₂ - y₁) = 4 * σ := div_mul_cancel₀ _ (by linarith)
  set m := -(2 * σ) - l * y₁ with hm
  set e' := min (y₁ / 2) (min (y₂ / 2) ((y₂ - y₁) / 4)) with he'
  have he0 : 0 < e' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have he1 : e' ≤ y₁ / 2 := min_le_left _ _
  have he2 : e' ≤ y₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e' ≤ (y₂ - y₁) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let χ : ContDiffBump ((y₁ + y₂) / 2) := ⟨(y₂ - y₁) / 2, (y₂ - y₁) / 2 + e', by linarith, by linarith⟩
  have hχ1 : ∀ y ∈ Icc y₁ y₂, χ y = 1 := fun y hy => χ.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, abs_le]; change _ ≤ _ ∧ _ ≤ _; constructor <;> simp only [χ] <;> linarith [hy.1, hy.2])
  have hχ0 : ∀ y, y ∉ Icc (y₁ - e') (y₂ + e') → χ y = 0 := fun y hy => χ.zero_of_le_dist (by
    by_contra hcon
    push Not at hcon
    rw [Real.dist_eq, abs_lt] at hcon
    simp only [χ] at hcon
    exact hy ⟨by linarith [hcon.1], by linarith [hcon.2]⟩)
  set w : ℝ → ℝ := fun y => N₀ + χ y * (τ y + (l * y + m) - N₀) with hw
  have hws : ContDiffOn ℝ ∞ w (Ioo 0 δ) :=
    contDiffOn_const.add (χ.contDiff.contDiffOn.mul ((hτ.add (by fun_prop)).sub contDiffOn_const))
  have w1 : ∀ y ∈ Icc y₁ y₂, w y = τ y + (l * y + m) := fun y hy => by simp only [hw, hχ1 y hy]; ring
  have w2 : ∀ y, 0 < y → y ≤ y₁ → w y - τ y ≤ -(2 * σ) := fun y h1 h2 => by
    have h3 := hr₁' y h1 (by linarith)
    have h4 : l * y + m ≤ -(2 * σ) := by simp only [hm]; nlinarith
    have h5 := χ.nonneg (x := y); have h6 := χ.le_one (x := y)
    simp only [hw]
    nlinarith
  have w3 : ∀ y, y₂ ≤ y → y ≤ d → 2 * σ ≤ w y - τ y := fun y h1 h2 => by
    have h3 := hN₀ y ⟨h1, h2⟩
    have h4 : 2 * σ ≤ l * y + m := by simp only [hm]; nlinarith
    have h5 := χ.nonneg (x := y); have h6 := χ.le_one (x := y)
    simp only [hw]
    nlinarith
  have w4 : ∀ y, ν ≤ w y := fun y => by
    by_cases hy : y ∈ Icc (y₁ - e') (y₂ + e')
    · have h3 := hr' y (by linarith [hy.1]) (by linarith [hy.2])
      have h4 : -(3 * σ) ≤ l * y + m := by simp only [hm]; nlinarith [hy.1]
      have h5 := χ.nonneg (x := y); have h6 := χ.le_one (x := y)
      simp only [hw]
      nlinarith
    · simp only [hw, hχ0 y hy]; linarith
  -- the strip chart
  obtain ⟨G, ho, hG, hGE⟩ := F.strip_chart hS
  set S := F.E Q '' {q | |q.2| < δ} with hSd
  have hcS : ∀ θ, c₀ θ ∈ S → ∃ y ∈ Ioo 0 δ, c₀ θ = F.E Q (-τ y, y) ∧ c₀ θ = c₀ (ϑ y) := by
    rintro θ ⟨⟨s, y⟩, hy, he⟩
    have hy' : |y| < δ := hy
    have hsy : sec X Q y = F.P c₀ (-s, θ) := by simp only [P]; rw [← he]; exact (F.back _ _).symm
    have hy0 : 0 < y := by
      by_contra hcon
      push Not at hcon
      exact hnon y (abs_lt.1 hy').1 hcon (by rw [hsy]; exact F.P_bas h _)
    have hyI : y ∈ Ioo 0 δ := ⟨hy0, (abs_lt.1 hy').2⟩
    obtain ⟨h1, h2⟩ := F.P_inj h (hsy.symm.trans (hP y hyI).symm)
    exact ⟨y, hyI, by rw [← he, ← h1, neg_neg], h2⟩
  let u : ℝ → ℝ := fun θ => if c₀ θ ∈ S then w (G (c₀ θ)).2 else N₀
  have huy : ∀ θ, ∀ y ∈ Ioo 0 δ, c₀ θ = F.E Q (-τ y, y) → u θ = w y := fun θ y hy he => by
    have h1 : c₀ θ ∈ S := by rw [he]; exact ⟨_, hIδ y hy, rfl⟩
    simp only [u, if_pos h1]
    rw [he, hGE _ (hIδ y hy)]
  have hθy : ∀ θ, ∀ y ∈ Ioo 0 δ, c₀ θ = F.E Q (-τ y, y) → F.P c₀ (u θ, θ) = F.E Q (w y - τ y, y) := fun θ y hy he => by
    simp only [P]
    rw [huy θ y hy he, he]
    simp only [E]
    rw [F.add]; rfl
  have hus : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    by_cases hθ : c₀ θ ∈ S
    · obtain ⟨y, hy, he, -⟩ := hcS θ hθ
      have h1 : ContDiffAt ℝ ∞ (fun θ => (G (c₀ θ)).2) θ :=
        contDiffAt_snd.comp θ ((hG.contDiffAt (ho.mem_nhds hθ)).comp θ h.s.contDiffAt)
      have h2 : ContDiffAt ℝ ∞ w ((G (c₀ θ)).2) := by
        rw [he, hGE _ (hIδ y hy)]; exact hws.contDiffAt (hoI.mem_nhds hy)
      refine (h2.comp θ h1).congr_of_eventuallyEq ?_
      filter_upwards [h.s.continuous.continuousAt.eventually (ho.mem_nhds hθ)] with θ' hθ'
      exact if_pos hθ'
    · have hK : IsCompact ((fun y => c₀ (ϑ y)) '' Icc (y₁ - e') (y₂ + e')) :=
        isCompact_Icc.image_of_continuousOn (h.s.continuous.comp_continuousOn (hϑ.continuousOn.mono fun y hy =>
          ⟨by linarith [hy.1], by linarith [hy.2]⟩))
      have h1 : c₀ θ ∉ (fun y => c₀ (ϑ y)) '' Icc (y₁ - e') (y₂ + e') := by
        rintro ⟨y, hy, he⟩
        have hyI : y ∈ Ioo 0 δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        refine hθ ?_
        rw [← he]; simp only; rw [hcE y hyI]; exact ⟨_, hIδ y hyI, rfl⟩
      refine (contDiffAt_const (c := N₀)).congr_of_eventuallyEq ?_
      filter_upwards [h.s.continuous.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h1)] with θ' hθ'
      by_cases h2 : c₀ θ' ∈ S
      · obtain ⟨y, hy, he, he2⟩ := hcS θ' h2
        rw [huy θ' y hy he]
        have : y ∉ Icc (y₁ - e') (y₂ + e') := fun h3 => hθ' ⟨y, h3, he2.symm⟩
        simp only [hw, hχ0 y this]; ring
      · exact if_neg h2
  refine ⟨u, ϑ, y₁, y₂, l, m, hus, fun θ => by simp only [u, h.per], fun θ => ?_, hy₁0, hy₁₂, by linarith, hl0, by simp only [hm]; ring,
    by simp only [hm]; linarith, hϑ, fun y hy => ?_, fun y hy => ?_, fun θ => ?_, fun y hy y' hy' he => ?_⟩
  · by_cases hθ : c₀ θ ∈ S
    · simp only [u, if_pos hθ]; exact w4 _
    · simp only [u, if_neg hθ]; exact hN₀ν
  · have h1 : HasDerivAt τ (deriv τ y) y := ((hτ.contDiffAt (hoI.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt ϑ (deriv ϑ y) y := ((hϑ.contDiffAt (hoI.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    have h3 := ((F.P_smooth h).differentiable (by simp) (τ y, ϑ y)).hasFDerivAt.comp_hasDerivAt y (h1.prodMk h2)
    have h4 : (F.P c₀ ∘ fun y => (τ y, ϑ y)) =ᶠ[𝓝 y] sec X Q := by
      filter_upwards [hoI.mem_nhds hy] with v hv using hP v hv
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (sec_d X Q y)
    have h6 := F.om_P h (τ y, ϑ y) (deriv τ y, deriv ϑ y)
    rw [h5, hP y hy] at h6
    have h7 : 0 < deriv ϑ y * (F.J (τ y) (c₀ (ϑ y)) * om (X (c₀ (ϑ y))) (deriv c₀ (ϑ y))) := by rw [← h6]; exact hS.tr y (hIδ y hy)
    exact pos_of_mul_pos_left h7 (mul_pos (F.J_pos _ _) (h.tr _)).le
  · have hyI : y ∈ Ioo 0 δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hθy (ϑ y) y hyI (hcE y hyI), w1 y hy]
    congr 2; ring
  · by_cases hθ : c₀ θ ∈ S
    · obtain ⟨y, hy, he, he2⟩ := hcS θ hθ
      by_cases h1 : y ∈ Icc y₁ y₂
      · exact Or.inl ⟨y, h1, he2.symm⟩
      · refine Or.inr (Or.inr ⟨w y - τ y, y, hIδ y hy, hθy θ y hy he, ?_⟩)
        rcases lt_or_ge y y₁ with h2 | h2
        · left; have := w2 y hy.1 h2.le; rw [abs_of_nonpos (by linarith)]; linarith
        · have h3 : y₂ < y := by by_contra h4; exact h1 ⟨h2, not_lt.1 h4⟩
          rcases le_total y d with h4 | h4
          · left; exact (w3 y h3.le h4).trans (le_abs_self _)
          · right; exact h4.trans (le_abs_self _)
    · refine Or.inr (Or.inl ?_)
      rintro ⟨⟨s, y⟩, hy, he⟩
      refine hθ ⟨(s - u θ, y), hy, ?_⟩
      simp only [P, E] at he ⊢
      rw [show s - u θ = -(u θ) + s by ring, ← F.add, he, F.back]
  · have h1 : F.E Q (-τ y, y) = F.E Q (-τ y', y') := by rw [← hcE y hy, ← hcE y' hy', he]
    exact congrArg Prod.snd (F.E_injOn hS (p := (-τ y, y)) (q := (-τ y', y')) (hIδ y hy) (hIδ y' hy') h1)

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem Ins.image {C Ω O : Set ℂ} (h : Ins C Ω O) (H : ℂ ≃ₜ ℂ) : Ins (H '' C) (H '' Ω) (H '' O) where
  o := H.isOpenMap _ h.o
  o' := H.isOpenMap _ h.o'
  c := h.c.image _ H.continuous.continuousOn
  c' := h.c'.image _ H.continuous.continuousOn
  b := (h.cpt.image H.continuous).isBounded.subset (image_mono subset_closure)
  b' := fun hb => h.b' (by
    have h1 := (hb.isCompact_closure.image H.symm.continuous).isBounded
    refine h1.subset fun z hz => ⟨H z, subset_closure ⟨z, hz, rfl⟩, H.symm_apply_apply z⟩)
  dj := (disjoint_image_iff H.injective).2 h.dj
  un := by rw [← image_union, h.un, image_compl_eq H.bijective]
  fr := by rw [← H.image_frontier, h.fr]
  fr' := by rw [← H.image_frontier, h.fr']

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {a Q : ℂ} {c₀ : ℝ → ℂ} {D : Set ℂ} {δ : ℝ}

private theorem WJ_d (F : CF X Φ) {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (t : ℝ) (x : ℂ) :
    HasDerivAt (fun t => W (Φ t x) * F.J t x) (dv (fun z => W z • X z) (Φ t x) * F.J t x) t := by
  have h1 := ((hW.differentiable (by simp) (Φ t x)).hasFDerivAt.comp_hasDerivAt t (F.d t x)).mul (F.J_d t x)
  refine h1.congr_deriv ?_
  simp only [Function.comp]
  rw [dv_smul hW F.Xs]; ring

/-- Exponential decay of the weighted area factor. -/
private theorem WJ_decay (F : CF X Φ) {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) {N : Set ℂ} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁0 : 0 < C₁)
    (hdv : ∀ z ∈ N, dv (fun z => W z • X z) z ≤ -c₁) (hC₁ : ∀ z ∈ N, W z ≤ C₁) {x : ℂ} (hx : ∀ t ≥ 0, Φ t x ∈ N) {t : ℝ} (ht : 0 ≤ t) :
    W (Φ t x) * F.J t x ≤ W x * Real.exp (-(c₁ / C₁) * t) := by
  have h1 : ∀ t, HasDerivAt (fun t => W (Φ t x) * F.J t x * Real.exp (c₁ / C₁ * t))
      ((dv (fun z => W z • X z) (Φ t x) * F.J t x) * Real.exp (c₁ / C₁ * t) + W (Φ t x) * F.J t x * (Real.exp (c₁ / C₁ * t) * (c₁ / C₁))) t := fun t => by
    have h2 : HasDerivAt (fun t => Real.exp (c₁ / C₁ * t)) (Real.exp (c₁ / C₁ * t) * (c₁ / C₁)) t := by
      simpa using ((hasDerivAt_id t).const_mul (c₁ / C₁)).exp
    exact (F.WJ_d hW t x).mul h2
  have h3 : AntitoneOn (fun t => W (Φ t x) * F.J t x * Real.exp (c₁ / C₁ * t)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => (h1 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(h1 t).deriv]
    have h4 := hx t (le_of_lt ht)
    have h5 := hdv _ h4
    have h6 : W (Φ t x) * (c₁ / C₁) ≤ c₁ := by
      calc _ ≤ C₁ * (c₁ / C₁) := mul_le_mul_of_nonneg_right (hC₁ _ h4) (by positivity)
        _ = c₁ := by field_simp
    have h7 : 0 < F.J t x * Real.exp (c₁ / C₁ * t) := mul_pos (F.J_pos _ _) (Real.exp_pos _)
    have h8 : (dv (fun z => W z • X z) (Φ t x) + W (Φ t x) * (c₁ / C₁)) * (F.J t x * Real.exp (c₁ / C₁ * t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) h7.le
    linarith
  have h9 := h3 (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (show t ∈ Ici 0 from ht) ht
  simp only [F.zero, F.J_zero, mul_zero, Real.exp_zero, mul_one] at h9
  have h10 : Real.exp (-(c₁ / C₁) * t) * Real.exp (c₁ / C₁ * t) = 1 := by rw [← Real.exp_add]; simp
  have h11 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-(c₁ / C₁) * t)).le
  calc W (Φ t x) * F.J t x = Real.exp (-(c₁ / C₁) * t) * (W (Φ t x) * F.J t x * Real.exp (c₁ / C₁ * t)) := by
        linear_combination (-(W (Φ t x) * F.J t x)) * h10
    _ ≤ _ := h11
    _ = _ := by ring

/-- A loop around the source with total flux zero. -/
private theorem loop_ex (F : CF X Φ) (h : Cir X Φ a c₀ D) (hS : Strip X Φ Q δ)
    (hpos : ∀ u, 0 < u → u < δ → Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 a))
    (hnon : ∀ u, -δ < u → u ≤ 0 → ¬ Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 a))
    (hfar : ∀ T, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ t ≤ T, Φ (-t) (sec X Q u) ∉ range c₀)
    {W : ℂ → ℝ} (hW : ContDiff ℝ ∞ W) (hW0 : ∀ z, 0 < W z) {N : Set ℂ} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁0 : 0 < C₁)
    (hdv : ∀ z ∈ N, dv (fun z => W z • X z) z ≤ -c₁) (hC₁ : ∀ z ∈ N, W z ≤ C₁) (hcN : ∀ θ, ∀ t ≥ 0, Φ t (c₀ θ) ∈ N)
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hdδ : d < δ) (hbN : ∀ s y, |s| ≤ 2 * σ → |y| ≤ d → F.E Q (s, y) ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ → ℂ) (Ω O : Set ℂ), ContDiff ℝ ∞ c ∧ (∀ t, c (t + 1) = c t) ∧ (∀ s t, c s = c t → ∃ n : ℤ, s = t + n) ∧ (∀ t, deriv c t ≠ 0) ∧
      ∫ t in (0 : ℝ)..1, om (W (c t) • X (c t)) (deriv c t) = 0 ∧
      (∀ t, om (W (c t) • X (c t)) (deriv c t) = 0 → ∃ μ : ℝ, 0 < μ ∧ W (c t) • X (c t) = μ • deriv c t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..s, om (W (c t) • X (c t)) (deriv c t)| < ε) ∧
      range c ⊆ N ∧ Ins (range c) Ω O ∧ a ∈ Ω ∧ ∀ z ∈ Ω, X z = 0 → z = a := by
  have hEs := F.E_smooth Q
  have hPs := F.P_smooth h
  -- the density in the strip
  set ρ : ℝ × ℝ → ℝ := fun p => W (F.E Q p) * (F.J p.1 (sec X Q p.2) * trv X Q p.2) with hρd
  set ρs : ℝ × ℝ → ℝ := fun p => dv (fun z => W z • X z) (F.E Q p) * (F.J p.1 (sec X Q p.2) * trv X Q p.2) with hρsd
  have hJt : Continuous fun p : ℝ × ℝ => F.J p.1 (sec X Q p.2) * trv X Q p.2 :=
    (F.Jcont.comp (continuous_fst.prodMk ((sec_smooth X Q).continuous.comp continuous_snd))).mul ((trv_cont F.Xs.continuous Q).comp continuous_snd)
  have hρ : Continuous ρ := (hW.continuous.comp hEs.continuous).mul hJt
  have hρsc : Continuous ρs := ((dv_cont (hW.smul F.Xs)).comp hEs.continuous).mul hJt
  have hρd' : ∀ s y, HasDerivAt (fun s => ρ (s, y)) (ρs (s, y)) s := fun s y => by
    have := (F.WJ_d hW s (sec X Q y)).mul_const (trv X Q y)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [hρsd, E]; ring
    · simp only [hρd, E]; ring
  have hneg : ∀ s y, |s| ≤ 2 * σ → |y| ≤ d → ρs (s, y) < 0 := fun s y hs hy =>
    mul_neg_of_neg_of_pos (by linarith [hdv _ (hbN s y hs hy)]) (mul_pos (F.J_pos _ _) (hS.tr y (hy.trans_lt hdδ)))
  have hρE : ∀ (p w : ℝ × ℝ), om (W (F.E Q p) • X (F.E Q p)) (fderiv ℝ (F.E Q) p w) = ρ p * w.2 := fun p w => by
    rw [om_smul_left, F.om_E]; simp only [hρd]; ring
  -- cut-off functions
  let κb : ContDiffBump (0 : ℝ) := ⟨σ / 2, σ, by linarith, by linarith⟩
  let βb : ContDiffBump (0 : ℝ) := ⟨d / 2, d, by linarith, by linarith⟩
  have hκσ : ∀ s, σ ≤ |s| → κb s = 0 := fun s hs => κb.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hβd : ∀ y, d ≤ |y| → βb y = 0 := fun s hs => βb.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hβ1 : ∀ y, |y| ≤ d / 2 → βb y = 1 := fun y hy => βb.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy)
  have hκ0 : κb 0 = 1 := κb.one_of_mem_closedBall (by simpa using (half_pos hσ).le)
  obtain ⟨k₀, hk₀, hk₀d, ys, hys, hysd, b, hb, H⟩ := push_int hρ hρsc hρd' hσ hd hneg κb.contDiff (fun s => κb.nonneg) (fun s => κb.le_one) hκσ
    (by rw [hκ0]; exact one_pos) (half_pos hε)
  -- the decay
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ∀ θ, |W (c₀ θ) * om (X (c₀ θ)) (deriv c₀ θ)| ≤ M₀ := by
    have hc : Continuous fun θ => W (c₀ θ) * om (X (c₀ θ)) (deriv c₀ θ) :=
      (hW.continuous.comp h.s.continuous).mul (om_cont (F.Xs.continuous.comp h.s.continuous) (h.s.continuous_deriv (by simp)))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨M₀, fun θ => ?_⟩
    have hp : Function.Periodic (fun θ => W (c₀ θ) * om (X (c₀ θ)) (deriv c₀ θ)) 1 := fun θ => by
      have h1 : deriv c₀ (θ + 1) = deriv c₀ θ := by rw [← deriv_comp_add_const]; congr 1; exact funext h.per
      simp only [h.per, h1]
    have h2 := hp.int_mul ⌊θ⌋ (Int.fract θ)
    rw [mul_one, Int.fract_add_floor] at h2
    rw [h2]
    exact hM₀ _ ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  obtain ⟨ν, hν0, hν⟩ : ∃ ν > 0, M₀ * Real.exp (-(c₁ / C₁) * ν) < min (ε / 2) (b / 2) := by
    have h1 : Tendsto (fun ν : ℝ => M₀ * Real.exp (-(c₁ / C₁) * ν)) atTop (𝓝 (M₀ * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)))).const_mul M₀
    rw [mul_zero] at h1
    obtain ⟨ν, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (lt_min (half_pos hε) (half_pos hb)))).and (eventually_gt_atTop 0)).exists
    exact ⟨ν, h3, h2⟩
  set φ := M₀ * Real.exp (-(c₁ / C₁) * ν) with hφ
  obtain ⟨u, ϑ, y₁, y₂, l, m, hu, hup, huν, hy₁, hy₁₂, hy₂, hl, e1, e2, hϑ, hϑ', harc, hoff, hϑi⟩ :=
    F.graph_loop h hS hpos hnon hfar (σ := σ) (d := d) (ys := ys) (ν := ν) hσ hd hdδ hys (by linarith)
  have hu0 : ∀ θ, 0 < u θ := fun θ => hν0.trans_le (huν θ)
  have hoI : IsOpen (Ioo (0 : ℝ) δ) := isOpen_Ioo
  have hII : Icc y₁ y₂ ⊆ Ioo 0 δ := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hϑd : ∀ y ∈ Ioo 0 δ, HasDerivAt ϑ (deriv ϑ y) y := fun y hy => ((hϑ.contDiffAt (hoI.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  have hϑmono : StrictMonoOn ϑ (Ioo 0 δ) := strictMonoOn_of_deriv_pos (convex_Ioo 0 δ) hϑ.continuousOn (by rw [interior_Ioo]; exact hϑ')
  -- the unpushed loop
  set ct : ℝ → ℂ := fun θ => F.P c₀ (u θ, θ) with hct
  have hcts : ContDiff ℝ ∞ ct := hPs.comp (hu.prodMk contDiff_id)
  have hctp : ∀ θ, ct (θ + 1) = ct θ := fun θ => by simp only [hct, P, hup, h.per]
  have hcti : ∀ s t, ct s = ct t → ∃ n : ℤ, s = t + n := fun s t he => h.inj _ _ (F.P_inj h he).2
  have hctd : ∀ θ, HasDerivAt ct (fderiv ℝ (F.P c₀) (u θ, θ) (deriv u θ, 1)) θ := fun θ =>
    (hPs.differentiable (by simp) (u θ, θ)).hasFDerivAt.comp_hasDerivAt θ (f := fun θ => (u θ, θ)) (((hu.differentiable (by simp) θ).hasDerivAt).prodMk (hasDerivAt_id' θ))
  have hf0 : ∀ θ, 0 < om (W (ct θ) • X (ct θ)) (deriv ct θ) ∧ om (W (ct θ) • X (ct θ)) (deriv ct θ) ≤ φ := fun θ => by
    have e : om (W (ct θ) • X (ct θ)) (deriv ct θ) = W (ct θ) * F.J (u θ) (c₀ θ) * om (X (c₀ θ)) (deriv c₀ θ) := by
      rw [(hctd θ).deriv, om_smul_left]
      have := F.om_P h (u θ, θ) (deriv u θ, 1)
      simp only [hct]
      rw [this]; ring
    rw [e]
    refine ⟨mul_pos (mul_pos (hW0 _) (F.J_pos _ _)) (h.tr θ), ?_⟩
    have h1 := F.WJ_decay hW hW0 hc₁ hC₁0 hdv hC₁ (hcN θ) (hu0 θ).le
    have h2 : Real.exp (-(c₁ / C₁) * u θ) ≤ Real.exp (-(c₁ / C₁) * ν) := Real.exp_le_exp.2 (by
      have : 0 < c₁ / C₁ := by positivity
      nlinarith [huν θ])
    have h3 := (le_abs_self _).trans (hM₀ θ)
    calc _ ≤ W (c₀ θ) * Real.exp (-(c₁ / C₁) * u θ) * om (X (c₀ θ)) (deriv c₀ θ) := mul_le_mul_of_nonneg_right h1 (h.tr θ).le
      _ = W (c₀ θ) * om (X (c₀ θ)) (deriv c₀ θ) * Real.exp (-(c₁ / C₁) * u θ) := by ring
      _ ≤ M₀ * Real.exp (-(c₁ / C₁) * ν) := mul_le_mul h3 h2 (Real.exp_pos _).le hM₀0
  have hctne : ∀ θ, deriv ct θ ≠ 0 := fun θ h0 => by
    have := (hf0 θ).1; rw [h0] at this; simp [om] at this
  -- the push
  obtain ⟨V, Ψ, FV, hΨ1, hΨ2, hΨ3, hΨ4⟩ := F.push_flow hS (σ := σ) (d := d) κb.contDiff βb.contDiff hκσ hβd hdδ
  set K : ℝ × ℝ → ℂ := fun p => Ψ p.1 (ct p.2) with hK
  have hKs : ContDiff ℝ ∞ K := FV.s.comp (contDiff_fst.prodMk (hcts.comp contDiff_snd))
  have hKk : ∀ k, ContDiff ℝ ∞ fun θ => K (k, θ) := fun k => hKs.comp (contDiff_const.prodMk contDiff_id)
  have hKd : ∀ k θ, HasDerivAt (fun θ => K (k, θ)) (fderiv ℝ K (k, θ) (0, 1)) θ := fun k θ =>
    (hKs.differentiable (by simp) (k, θ)).hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' θ))
  set f : ℝ → ℝ → ℝ := fun k θ => om (W (K (k, θ)) • X (K (k, θ))) (deriv (fun θ => K (k, θ)) θ) with hf
  have hfc : Continuous (Function.uncurry f) := by
    have : Function.uncurry f = fun p => om (W (K p) • X (K p)) (fderiv ℝ K p (0, 1)) := by
      ext ⟨k, θ⟩; simp only [Function.uncurry, hf, (hKd k θ).deriv]
    rw [this]
    exact om_cont ((hW.continuous.comp hKs.continuous).smul (F.Xs.continuous.comp hKs.continuous)) ((hKs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hfk : ∀ k, Continuous (f k) := fun k => hfc.comp (continuous_const.prodMk continuous_id)
  have hKp : ∀ k θ, K (k, θ + 1) = K (k, θ) := fun k θ => by simp only [hK, hctp]
  have hfp : ∀ k, Function.Periodic (f k) 1 := fun k θ => by
    have h1 : deriv (fun θ => K (k, θ)) (θ + 1) = deriv (fun θ => K (k, θ)) θ := by
      rw [← deriv_comp_add_const]; congr 1; exact funext (hKp k)
    simp only [hf, hKp, h1]
  -- away from the arc nothing moves
  set A : Set ℂ := (fun y => c₀ (ϑ y)) '' Icc y₁ y₂ with hA
  have hAc : IsClosed A := (isCompact_Icc.image_of_continuousOn (h.s.continuous.comp_continuousOn (hϑ.continuousOn.mono hII))).isClosed
  have hKfix : ∀ k θ, c₀ θ ∉ A → K (k, θ) = ct θ := fun k θ hθ => by
    rcases hoff θ with ⟨y, hy, he⟩ | h1 | ⟨s, y, hy, he, h1⟩
    · exact absurd ⟨y, hy, he⟩ hθ
    · exact hΨ3 k _ h1
    · simp only [hK, hct]
      rw [he]
      refine hΨ2 k s y hy ?_
      rcases h1 with h1 | h1
      · rw [hκσ s (by linarith), zero_mul]
      · rw [hβd y h1, mul_zero]
  have hfoff : ∀ k θ, c₀ θ ∉ A → f k θ = om (W (ct θ) • X (ct θ)) (deriv ct θ) := fun k θ hθ => by
    have h1 : (fun θ => K (k, θ)) =ᶠ[𝓝 θ] ct := by
      filter_upwards [h.s.continuous.continuousAt.eventually (hAc.isOpen_compl.mem_nhds hθ)] with θ' hθ' using hKfix k θ' hθ'
    simp only [hf]
    rw [h1.deriv_eq, hKfix k θ hθ]
  -- on the arc
  have hKarc : ∀ k ∈ Icc 0 k₀, ∀ y ∈ Icc y₁ y₂, K (k, ϑ y) = F.E Q (l * y + m, y - k * κb (l * y + m)) := fun k hk y hy => by
    simp only [hK, hct]
    rw [harc y hy]
    refine hΨ1 k hk.1 _ y (fun v hv => ?_) κb.nonneg
    have h7 : k * κb (l * y + m) ≤ k₀ := by nlinarith [hk.1, hk.2, κb.nonneg (x := l * y + m), κb.le_one (x := l * y + m)]
    have h8 : |v| ≤ d / 2 := abs_le.2 ⟨by linarith [hv.1, hy.1], by linarith [hv.2, hy.2]⟩
    exact ⟨hβ1 v h8, by linarith⟩
  have hLb : ∀ y ∈ Icc y₁ y₂, |l * y + m| ≤ 2 * σ := fun v hv => abs_le.2 ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hYb : ∀ k ∈ Icc 0 k₀, ∀ v ∈ Icc y₁ y₂, |v - k * κb (l * v + m)| ≤ d := fun k hk v hv => by
    have h7 : k * κb (l * v + m) ≤ k₀ := by nlinarith [hk.1, hk.2, κb.nonneg (x := l * v + m), κb.le_one (x := l * v + m)]
    have h8 : 0 ≤ k * κb (l * v + m) := mul_nonneg hk.1 κb.nonneg
    exact abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hdarc : ∀ k ∈ Icc 0 k₀, ∀ y ∈ Icc y₁ y₂, deriv ϑ y • deriv (fun θ => K (k, θ)) (ϑ y) =
      fderiv ℝ (F.E Q) (l * y + m, y - k * κb (l * y + m)) (l, 1 - k * (deriv κb (l * y + m) * l)) := fun k hk y hy => by
    have b1 : HasDerivAt (fun y => K (k, ϑ y)) (deriv ϑ y • deriv (fun θ => K (k, θ)) (ϑ y)) y := by
      have := ((hKk k).differentiable (by simp) (ϑ y)).hasDerivAt
      exact HasDerivAt.scomp y this (hϑd y (hII hy))
    have a1 : HasDerivAt (fun v : ℝ => l * v + m) l y := by simpa using ((hasDerivAt_id y).const_mul l).add_const m
    have a2 : HasDerivAt (fun v : ℝ => v - k * κb (l * v + m)) (1 - k * (deriv κb (l * y + m) * l)) y :=
      (hasDerivAt_id' y).sub (((((κb.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp y a1).const_mul k)
    have b2 := ((hEs.differentiable (by simp) (l * y + m, y - k * κb (l * y + m))).hasFDerivAt).comp_hasDerivAt y (a1.prodMk a2)
    have b3 := b2.hasDerivWithinAt (s := Icc y₁ y₂) |>.congr (fun v hv => hKarc k hk v hv) (hKarc k hk y hy)
    exact (uniqueDiffOn_Icc hy₁₂ y hy).eq_deriv _ b1.hasDerivWithinAt b3
  have hfarc : ∀ k ∈ Icc 0 k₀, ∀ y ∈ Icc y₁ y₂, f k (ϑ y) * deriv ϑ y =
      ρ (l * y + m, y - k * κb (l * y + m)) * (1 - k * (deriv κb (l * y + m) * l)) := fun k hk y hy => by
    have h1 := hρE (l * y + m, y - k * κb (l * y + m)) (l, 1 - k * (deriv κb (l * y + m) * l))
    rw [← hdarc k hk y hy, om_smul_right, ← hKarc k hk y hy] at h1
    rw [← h1]; simp only [hf]; ring
  -- the integrals
  have hint : ∀ k ∈ Icc 0 k₀, ∀ y ∈ Icc y₁ y₂, ∫ θ in (ϑ y₁)..(ϑ y), f k θ =
      ∫ v in y₁..y, ρ (l * v + m, v - k * κb (l * v + m)) * (1 - k * (deriv κb (l * v + m) * l)) := fun k hk y hy => by
    have hsub : uIcc y₁ y ⊆ Icc y₁ y₂ := by rw [uIcc_of_le hy.1]; exact Icc_subset_Icc_right hy.2
    rw [← intervalIntegral.integral_comp_mul_deriv (a := y₁) (b := y) (f := ϑ) (f' := deriv ϑ) (g := f k) (fun v hv => hϑd v (hII (hsub hv)))
      ((((contDiffOn_infty_iff_deriv_of_isOpen hoI).1 hϑ).2.continuousOn).mono (hsub.trans hII)) (hfk k)]
    exact intervalIntegral.integral_congr fun v hv => hfarc k hk v (hsub hv)
  have hθ12 : ϑ y₁ < ϑ y₂ := hϑmono (hII ⟨le_rfl, hy₁₂.le⟩) (hII ⟨hy₁₂.le, le_rfl⟩) hy₁₂
  have hsurj : ∀ s ∈ Icc (ϑ y₁) (ϑ y₂), ∃ y ∈ Icc y₁ y₂, ϑ y = s := fun s hs =>
    intermediate_value_Icc hy₁₂.le (hϑ.continuousOn.mono hII) hs
  have hθ21 : ϑ y₂ < ϑ y₁ + 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, he⟩ := hsurj (ϑ y₁ + 1) ⟨by linarith, hcon⟩
    have h1 : y = y₁ := hϑi y (hII hy) y₁ (hII ⟨le_rfl, hy₁₂.le⟩) (by rw [he, h.per])
    rw [h1] at he; linarith
  have houtA : ∀ θ, ϑ y₂ < θ → θ < ϑ y₁ + 1 → c₀ θ ∉ A := by
    rintro θ h1 h2 ⟨y, hy, he⟩
    obtain ⟨n, hn⟩ := h.inj _ _ he
    have h3 := hϑmono.monotoneOn (hII ⟨le_rfl, hy₁₂.le⟩) (hII hy) hy.1
    have h4 := hϑmono.monotoneOn (hII hy) (hII ⟨hy₁₂.le, le_rfl⟩) hy.2
    have h5 : (n : ℝ) < 0 := by linarith
    have h6 : (-1 : ℝ) < n := by linarith
    have h7 : n < 0 := by exact_mod_cast h5
    have h8 : (-1 : ℤ) < n := by exact_mod_cast h6
    omega
  have hout : ∀ k, ∀ s ∈ Icc (ϑ y₂) (ϑ y₁ + 1), 0 ≤ ∫ θ in (ϑ y₂)..s, f k θ ∧ ∫ θ in (ϑ y₂)..s, f k θ ≤ φ := fun k s hs => by
    have h1 : ∀ θ ∈ Ioo (ϑ y₂) s, 0 ≤ f k θ ∧ f k θ ≤ φ := fun θ hθ => by
      rw [hfoff k θ (houtA θ hθ.1 (hθ.2.trans_le hs.2))]
      exact ⟨(hf0 θ).1.le, (hf0 θ).2⟩
    have hφ0 : 0 ≤ φ := mul_nonneg hM₀0 (Real.exp_pos _).le
    constructor
    · have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hs.1 (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ => (0 : ℝ)) volume _ _) ((hfk k).intervalIntegrable _ _) fun θ hθ => (h1 θ hθ).1
      simpa using this
    · have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hs.1 ((hfk k).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ => φ) volume _ _) fun θ hθ => (h1 θ hθ).2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      nlinarith [hs.1, hs.2]
  have hsplit : ∀ k s, ∫ θ in (ϑ y₁)..s, f k θ = (∫ θ in (ϑ y₁)..(ϑ y₂), f k θ) + ∫ θ in (ϑ y₂)..s, f k θ := fun k s =>
    (intervalIntegral.integral_add_adjacent_intervals ((hfk k).intervalIntegrable _ _) ((hfk k).intervalIntegrable _ _)).symm
  obtain ⟨H1, H2⟩ := H l m y₁ y₂ hl hy₁ hy₁₂ hy₂ e1 e2
  have hφε : φ < ε / 2 := hν.trans_le (min_le_left _ _)
  have hφb : φ < b / 2 := hν.trans_le (min_le_right _ _)
  -- a push with total flux zero
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ Icc 0 k₀, ∫ θ in (ϑ y₁)..(ϑ y₁ + 1), f k θ = 0 := by
    have hFc : Continuous fun k => ∫ θ in (ϑ y₁)..(ϑ y₁ + 1), f k θ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc _ _
    have h0 : 0 ≤ ∫ θ in (ϑ y₁)..(ϑ y₁ + 1), f 0 θ := by
      refine intervalIntegral.integral_nonneg (by linarith) fun θ _ => ?_
      have h1 : (fun θ => K (0, θ)) = ct := funext fun θ => FV.zero _
      have h2 : K (0, θ) = ct θ := FV.zero _
      simp only [hf]; rw [h1, h2]; exact (hf0 θ).1.le
    have h1 : ∫ θ in (ϑ y₁)..(ϑ y₁ + 1), f k₀ θ ≤ 0 := by
      rw [hsplit, hint k₀ ⟨hk₀.le, le_rfl⟩ y₂ ⟨hy₁₂.le, le_rfl⟩]
      linarith [(hout k₀ (ϑ y₁ + 1) ⟨hθ21.le, le_rfl⟩).2]
    obtain ⟨k, hk, he⟩ := intermediate_value_Icc' hk₀.le hFc.continuousOn ⟨h1, h0⟩
    exact ⟨k, hk, he⟩
  -- the loop
  obtain ⟨Ω₀, O₀, hI⟩ := ins_exists ct 1 one_pos hcts.continuous hctp (fun s t he => by obtain ⟨n, hn⟩ := hcti s t he; exact ⟨n, by rw [hn, mul_one]⟩)
  obtain ⟨haΩ, hzΩ⟩ := F.loop_inside h hu.continuous hup hu0 hI
  set c : ℝ → ℂ := fun t => K (k, t + ϑ y₁) with hc
  have hcd : ∀ t, deriv c t = deriv (fun θ => K (k, θ)) (t + ϑ y₁) := fun t => deriv_comp_add_const (fun θ => K (k, θ)) (ϑ y₁) t
  have hfc' : ∀ t, om (W (c t) • X (c t)) (deriv c t) = f k (t + ϑ y₁) := fun t => by rw [hcd]
  have hci : ∀ s, ∫ t in (0 : ℝ)..s, om (W (c t) • X (c t)) (deriv c t) = ∫ θ in (ϑ y₁)..(s + ϑ y₁), f k θ := fun s => by
    simp only [hfc']
    rw [intervalIntegral.integral_comp_add_right (fun θ => f k θ), zero_add]
  have hrange : range c = FV.homeo k '' range ct := by
    ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t + ϑ y₁, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t - ϑ y₁, by simp only [hc, hK, sub_add_cancel]; rfl⟩
  have harcθ : ∀ θ, c₀ θ ∈ A → ∃ y ∈ Icc y₁ y₂, ∃ n : ℤ, θ = ϑ y + n := by
    rintro θ ⟨y, hy, he⟩
    obtain ⟨n, hn⟩ := h.inj _ _ he.symm
    exact ⟨y, hy, n, hn⟩
  have hKpn : ∀ (n : ℤ) θ, K (k, θ + n) = K (k, θ) := fun n θ => by
    have h1 : Function.Periodic (fun θ => K (k, θ)) 1 := hKp k
    simpa using h1.int_mul n θ
  have hKdn : ∀ (n : ℤ) θ, deriv (fun θ => K (k, θ)) (θ + n) = deriv (fun θ => K (k, θ)) θ := fun n θ => by
    rw [← deriv_comp_add_const]; congr 1; exact funext (hKpn n)
  refine ⟨c, FV.homeo k '' Ω₀, FV.homeo k '' O₀, (hKk k).comp (contDiff_id.add contDiff_const), fun t => ?_, fun s t he => ?_, fun t => ?_, ?_, fun t ht => ?_,
    fun s hs => ?_, ?_, by rw [hrange]; exact hI.image _, ?_, ?_⟩
  · simp only [hc]; rw [show t + 1 + ϑ y₁ = (t + ϑ y₁) + 1 by ring, hKp]
  · obtain ⟨n, hn⟩ := hcti _ _ (FV.injective k he)
    exact ⟨n, by linarith⟩
  · rw [hcd]
    have h1 : deriv (fun θ => K (k, θ)) (t + ϑ y₁) = fderiv ℝ (Ψ k) (ct (t + ϑ y₁)) (deriv ct (t + ϑ y₁)) :=
      (((FV.sx k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (hcts.differentiable (by simp) _).hasDerivAt).deriv
    rw [h1]
    exact fun h0 => hctne _ (FV.inj k _ (h0.trans (map_zero _).symm))
  · rw [hci, add_comm]; exact hk0
  · rw [hfc'] at ht
    set θ := t + ϑ y₁ with hθ
    rw [hcd]
    by_cases hθA : c₀ θ ∈ A
    · obtain ⟨y, hy, n, hn⟩ := harcθ θ hθA
      have h1 : f k (ϑ y) = 0 := by
        have h2 := (hfp k).int_mul n (ϑ y)
        rw [mul_one, ← hn] at h2
        rw [← h2]; exact ht
      have h3 := hfarc k hk y hy
      rw [h1, zero_mul] at h3
      have h4 : 0 < ρ (l * y + m, y - k * κb (l * y + m)) := mul_pos (hW0 _) (mul_pos (F.J_pos _ _) (hS.tr _ ((hYb k hk y hy).trans_lt hdδ)))
      have h5 := (mul_eq_zero.1 h3.symm).resolve_left h4.ne'
      have h6 := hdarc k hk y hy
      rw [h5, F.E_d, zero_smul, add_zero] at h6
      simp only at h6
      rw [← hKarc k hk y hy] at h6
      have h7 := hϑ' y (hII hy)
      have h8 : c t = K (k, ϑ y) := by simp only [hc]; rw [← hθ, hn, hKpn]
      refine ⟨W (c t) * (deriv ϑ y / l), mul_pos (hW0 _) (div_pos h7 hl), ?_⟩
      rw [← hθ, hn, hKdn, h8, mul_smul, div_eq_inv_mul, mul_smul, h6, smul_smul l⁻¹ l, inv_mul_cancel₀ hl.ne', one_smul]
    · rw [hfoff k θ hθA] at ht
      exact absurd ht (hf0 θ).1.ne'
  · rw [hci]
    rcases le_total (s + ϑ y₁) (ϑ y₂) with h1 | h1
    · obtain ⟨y, hy, he⟩ := hsurj (s + ϑ y₁) ⟨by linarith [hs.1], h1⟩
      rw [← he, hint k hk y hy]
      exact (H1 k hk y hy).trans (by linarith)
    · have h2 := hout k (s + ϑ y₁) ⟨h1, by linarith [hs.2]⟩
      have h3 := abs_lt.1 (H1 k hk y₂ ⟨hy₁₂.le, le_rfl⟩)
      rw [← hint k hk y₂ ⟨hy₁₂.le, le_rfl⟩] at h3
      rw [hsplit, abs_lt]
      constructor <;> linarith
  · rintro _ ⟨t, rfl⟩
    simp only [hc]
    by_cases hθA : c₀ (t + ϑ y₁) ∈ A
    · obtain ⟨y, hy, n, hn⟩ := harcθ _ hθA
      rw [hn, hKpn, hKarc k hk y hy]
      exact hbN _ _ (hLb y hy) (hYb k hk y hy)
    · rw [hKfix k _ hθA]
      exact hcN _ _ (hu0 _).le
  · exact ⟨a, haΩ, hΨ4 k a h.z⟩
  · rintro _ ⟨z, hz, rfl⟩ h0
    have h1 : Ψ k (Ψ k z) = Ψ k z := hΨ4 k _ h0
    have h2 : Ψ k z = z := FV.injective k h1
    change Ψ k z = a
    rw [h2]
    refine hzΩ z hz ?_
    have : X (Ψ k z) = 0 := h0
    rwa [h2] at this

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

/-- The normal map of a closed curve. -/
private noncomputable def tubΨ (c : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := c p.1 + p.2 • (Complex.I * deriv c p.1)

private theorem tub_smooth {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (tubΨ c) := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  exact (hc.comp contDiff_fst).add (contDiff_snd.smul (contDiff_const.mul (h1.comp contDiff_fst)))

private theorem deriv_per {c : ℝ → ℂ} (hp : ∀ t, c (t + 1) = c t) (t : ℝ) : deriv c (t + 1) = deriv c t := by
  rw [← deriv_comp_add_const]; congr 1; exact funext hp

private theorem tub_per {c : ℝ → ℂ} (hp : ∀ t, c (t + 1) = c t) (n : ℤ) (t ν : ℝ) : tubΨ c (t + n, ν) = tubΨ c (t, ν) := by
  have h1 : Function.Periodic (fun t => tubΨ c (t, ν)) 1 := fun t => by simp only [tubΨ, hp, deriv_per hp]
  simpa using h1.int_mul n t

private theorem tub_d {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (t ν : ℝ) :
    fderiv ℝ (tubΨ c) (t, ν) (1, 0) = deriv c t + ν • (Complex.I * deriv (deriv c) t) ∧
      fderiv ℝ (tubΨ c) (t, ν) (0, 1) = Complex.I * deriv c t := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hF := ((tub_smooth hc).differentiable (by simp) (t, ν)).hasFDerivAt
  constructor
  · have a : HasDerivAt (fun s : ℝ => ((s, ν) : ℝ × ℝ)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
    refine (hF.comp_hasDerivAt t a).unique ?_
    exact ((hc.differentiable (by simp) t).hasDerivAt).add
      ((((h1.differentiable (by simp) t).hasDerivAt).const_mul Complex.I).const_smul ν)
  · have a : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) ν := (hasDerivAt_const _ _).prodMk (hasDerivAt_id ν)
    refine (hF.comp_hasDerivAt ν a).unique ?_
    have := (((hasDerivAt_id ν).smul_const (Complex.I * deriv c t))).const_add (c t)
    simpa [tubΨ, Function.comp_def] using this

/-- A closed embedded smooth curve has a tubular neighbourhood. -/
private theorem tub_exists {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t) (hi : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n)
    (hc' : ∀ t, deriv c t ≠ 0) {N : Set ℂ} (hN : IsOpen N) (hcN : range c ⊆ N) :
    ∃ η > 0, (∀ t ν, |ν| ≤ η → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) ∧ tubΨ c (t, ν) ∈ N) ∧
      ∀ s t μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n := by
  have hΨ := tub_smooth hc
  have h0 : ∀ t, tubΨ c (t, 0) = c t := fun t => by simp [tubΨ]
  have hom : Continuous fun p : ℝ × ℝ => om (fderiv ℝ (tubΨ c) p (1, 0)) (fderiv ℝ (tubΨ c) p (0, 1)) := by
    have := hΨ.continuous_fderiv (by simp)
    exact om_cont (this.clm_apply continuous_const) (this.clm_apply continuous_const)
  have hom0 : ∀ t, 0 < om (fderiv ℝ (tubΨ c) (t, 0) (1, 0)) (fderiv ℝ (tubΨ c) (t, 0) (0, 1)) := fun t => by
    rw [(tub_d hc t 0).1, (tub_d hc t 0).2, zero_smul, add_zero, om_I]
    exact Complex.normSq_pos.2 (hc' t)
  -- first bound: immersion and containment, by compactness of a period
  have hev : ∀ᶠ ν in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) ∧ tubΨ c (t, ν) ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hs : Continuous fun q : ℝ × ℝ => ((q.2, q.1) : ℝ × ℝ) := by fun_prop
    exact ((hom.comp hs).continuousAt.eventually (lt_mem_nhds (hom0 t))).and
      ((hΨ.continuous.comp hs).continuousAt.eventually (hN.mem_nhds (by change tubΨ c (t, 0) ∈ N; rw [h0]; exact hcN ⟨t, rfl⟩)))
  obtain ⟨η₁, hη₁, H₁⟩ := Metric.eventually_nhds_iff.1 hev
  have red : ∀ t : ℝ, ∃ n : ℤ, t - n ∈ Icc (0 : ℝ) 1 := fun t => ⟨⌊t⌋, by have := Int.floor_le t; constructor <;> linarith [Int.lt_floor_add_one t]⟩
  have dper : ∀ (n : ℤ) t ν v, fderiv ℝ (tubΨ c) (t + n, ν) v = fderiv ℝ (tubΨ c) (t, ν) v := fun n t ν v => by
    have e : tubΨ c = fun p => tubΨ c (p + ((n : ℝ), (0 : ℝ))) := funext fun p => by
      rw [show p + ((n : ℝ), (0 : ℝ)) = (p.1 + n, p.2) by ext <;> simp, tub_per hp]
    conv_rhs => rw [e, fderiv_comp_add_right]
    simp
  have A₁ : ∀ t ν, |ν| < η₁ → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)) ∧ tubΨ c (t, ν) ∈ N := by
    intro t ν hν
    obtain ⟨n, hn⟩ := red t
    have := H₁ (y := ν) (by simpa [Real.dist_eq] using hν) _ hn
    rw [← dper n (t - n) ν (1, 0), ← dper n (t - n) ν (0, 1), ← tub_per hp n (t - n) ν, sub_add_cancel] at this
    exact this
  -- injectivity, by contradiction
  have B : ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n := by
    have hcp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hloc : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        tubΨ c (p.1, q.1) = tubΨ c (p.2, q.2) → q.1 = q.2 ∧ ∃ n : ℤ, p.1 = p.2 + n := by
      refine hcp.eventually_forall_of_forall_eventually ?_
      rintro ⟨s, t⟩ -
      by_cases hst : c s = c t
      · obtain ⟨n, rfl⟩ := hi s t hst
        -- local injectivity at `(t, 0)`
        have hinj : Function.Injective (fderiv ℝ (tubΨ c) (t, 0)) := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨x, y⟩ hxy
          have e : fderiv ℝ (tubΨ c) (t, 0) (x, y) = x • fderiv ℝ (tubΨ c) (t, 0) (1, 0) + y • fderiv ℝ (tubΨ c) (t, 0) (0, 1) := by
            rw [← map_smul, ← map_smul, ← map_add]; simp
          rw [e] at hxy
          have h1 := congrArg (fun w => om w (fderiv ℝ (tubΨ c) (t, 0) (0, 1))) hxy
          have h2 := congrArg (fun w => om (fderiv ℝ (tubΨ c) (t, 0) (1, 0)) w) hxy
          have h3 := (hom0 t).ne'
          simp only [om_add_right, om_smul_right, om_self] at h2
          have h4 : om (x • fderiv ℝ (tubΨ c) (t, 0) (1, 0) + y • fderiv ℝ (tubΨ c) (t, 0) (0, 1)) (fderiv ℝ (tubΨ c) (t, 0) (0, 1)) =
              x * om (fderiv ℝ (tubΨ c) (t, 0) (1, 0)) (fderiv ℝ (tubΨ c) (t, 0) (0, 1)) := by
            rw [om_anti, om_add_right, om_smul_right, om_smul_right, om_self, om_anti (fderiv ℝ (tubΨ c) (t, 0) (0, 1))]; ring
          change om _ _ = om 0 _ at h1; rw [h4] at h1
          have hz : ∀ w : ℂ, om 0 w = 0 := fun w => by simp [om]
          have hz' : ∀ w : ℂ, om w 0 = 0 := fun w => by simp [om]
          rw [hz] at h1; rw [hz'] at h2
          have hx := (mul_eq_zero.1 h1).resolve_right h3
          rw [mul_zero, zero_add] at h2
          have hy := (mul_eq_zero.1 h2).resolve_right h3
          rw [hx, hy]; rfl
        obtain ⟨L, hL⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ (tubΨ c) (t, 0) : (ℝ × ℝ) →ₗ[ℝ] ℂ) (LinearMap.ker_eq_bot.2 hinj)
        have hstr : HasStrictFDerivAt (tubΨ c) (fderiv ℝ (tubΨ c) (t, 0)) (t, 0) := hΨ.contDiffAt.hasStrictFDerivAt (by simp)
        obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 ((t, 0) : ℝ × ℝ), InjOn (tubΨ c) U := by
          have hsurj : Function.Surjective (fderiv ℝ (tubΨ c) (t, 0) : (ℝ × ℝ) →ₗ[ℝ] ℂ) :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Complex.finrank_real_complex])).1 hinj
          let e := (LinearEquiv.ofBijective (fderiv ℝ (tubΨ c) (t, 0) : (ℝ × ℝ) →ₗ[ℝ] ℂ) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
          have hee : (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ (tubΨ c) (t, 0) := ContinuousLinearMap.ext fun _ => rfl
          have he : HasStrictFDerivAt (tubΨ c) (e : (ℝ × ℝ) →L[ℝ] ℂ) (t, 0) := by
            rw [hee]; exact hstr
          exact ⟨(he.toOpenPartialHomeomorph (tubΨ c)).source, (he.toOpenPartialHomeomorph (tubΨ c)).open_source.mem_nhds
            he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph (tubΨ c)).injOn⟩
        have k1 : Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.1 - n, q.1.1) : ℝ × ℝ)) (𝓝 (((0 : ℝ), (0 : ℝ)), (t + n, t))) (𝓝 (t, 0)) := by
          have : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.1 - n, q.1.1) : ℝ × ℝ) := by fun_prop
          have h := this.tendsto (((0 : ℝ), (0 : ℝ)), (t + n, t))
          simpa using h
        have k2 : Tendsto (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.2, q.1.2) : ℝ × ℝ)) (𝓝 (((0 : ℝ), (0 : ℝ)), (t + n, t))) (𝓝 (t, 0)) := by
          have : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.2, q.1.2) : ℝ × ℝ) := by fun_prop
          exact this.tendsto (((0 : ℝ), (0 : ℝ)), (t + n, t))
        filter_upwards [k1 hU, k2 hU] with q h1 h2 he
        have h3 : tubΨ c (q.2.1 - n, q.1.1) = tubΨ c (q.2.2, q.1.2) := by
          rw [← he, ← tub_per hp n, sub_add_cancel]
        have h4 := hUi h1 h2 h3
        have h5 : q.2.1 - n = q.2.2 := congrArg Prod.fst h4
        exact ⟨congrArg Prod.snd h4, n, by linarith⟩
      · have k : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => tubΨ c (q.2.1, q.1.1) - tubΨ c (q.2.2, q.1.2) :=
          (hΨ.continuous.comp (by fun_prop)).sub (hΨ.continuous.comp (by fun_prop))
        have hne : tubΨ c (s, 0) - tubΨ c (t, 0) ≠ 0 := by rw [h0, h0]; exact sub_ne_zero.2 hst
        have := (k.tendsto (((0 : ℝ), (0 : ℝ)), (s, t))).eventually (isOpen_ne.mem_nhds hne)
        filter_upwards [this] with q hq he
        exact absurd (sub_eq_zero.2 he) hq
    obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 hloc
    refine ⟨η / 2, half_pos hη, fun s hs t ht μ ν hμ hν he => ?_⟩
    exact H (y := (μ, ν)) (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; constructor <;> linarith) (s, t) ⟨hs, ht⟩ he
  obtain ⟨η₂, hη₂, H₂⟩ := B
  refine ⟨min (η₁ / 2) η₂, lt_min (half_pos hη₁) hη₂, fun t ν hν => A₁ t ν (by linarith [hν.trans (min_le_left _ _)]), fun s t μ ν hμ hν he => ?_⟩
  obtain ⟨n, hn⟩ := red s
  obtain ⟨m, hm⟩ := red t
  obtain ⟨h1, k, hk⟩ := H₂ _ hn _ hm μ ν (hμ.trans (min_le_right _ _)) (hν.trans (min_le_right _ _)) (by
    rw [← tub_per hp n (s - n), ← tub_per hp m (t - m), sub_add_cancel, sub_add_cancel]; exact he)
  exact ⟨h1, k + n - m, by push_cast; linarith⟩

/-- A function given in the tubular coordinates extends by zero to a smooth function on the plane. -/
private theorem tub_push {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, c (t + 1) = c t) {η : ℝ} (hη : 0 < η)
    (hom : ∀ t ν, |ν| ≤ η → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)))
    (hinj : ∀ s t μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : ∀ t ν, f (t + 1, ν) = f (t, ν)) {η' : ℝ} (hη' : 0 < η') (hηη : η' < η) (hfs : ∀ t ν, η' ≤ |ν| → f (t, ν) = 0) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t ν, |ν| < η → h (tubΨ c (t, ν)) = f (t, ν)) ∧
      ∀ z, z ∈ tsupport h → ∃ t ν, |ν| ≤ η' ∧ z = tubΨ c (t, ν) := by
  classical
  have hΨ := tub_smooth hc
  have hfpn : ∀ (n : ℤ) t ν, f (t + n, ν) = f (t, ν) := fun n t ν => by
    have h1 : Function.Periodic (fun t => f (t, ν)) 1 := fun t => hfp t ν
    simpa using h1.int_mul n t
  let h : ℂ → ℝ := fun z => if hz : ∃ p : ℝ × ℝ, |p.2| < η ∧ tubΨ c p = z then f hz.choose else 0
  have hh : ∀ t ν, |ν| < η → h (tubΨ c (t, ν)) = f (t, ν) := fun t ν hν => by
    have hz : ∃ p : ℝ × ℝ, |p.2| < η ∧ tubΨ c p = tubΨ c (t, ν) := ⟨(t, ν), hν, rfl⟩
    have h1 : h (tubΨ c (t, ν)) = f hz.choose := dif_pos hz
    obtain ⟨h2, h3⟩ := hz.choose_spec
    obtain ⟨h4, n, h5⟩ := hinj _ _ _ _ h2.le hν.le (show tubΨ c (hz.choose.1, hz.choose.2) = _ from h3)
    rw [h1, show hz.choose = (t + n, ν) from Prod.ext h5 h4, hfpn]
  -- the closed tube
  have hT : IsClosed (tubΨ c '' (univ ×ˢ Icc (-η') η')) := by
    have : tubΨ c '' (univ ×ˢ Icc (-η') η') = tubΨ c '' (Icc 0 1 ×ˢ Icc (-η') η') := by
      apply Subset.antisymm
      · rintro _ ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩
        refine ⟨(Int.fract t, ν), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hν⟩, ?_⟩
        rw [← tub_per hp ⌊t⌋, Int.fract_add_floor]
      · exact image_mono (prod_mono_left (subset_univ _))
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image hΨ.continuous).isClosed
  have hzero : ∀ z ∉ tubΨ c '' (univ ×ˢ Icc (-η') η'), h z = 0 := fun z hz => by
    by_cases hz' : ∃ p : ℝ × ℝ, |p.2| < η ∧ tubΨ c p = z
    · obtain ⟨⟨t, ν⟩, hν, rfl⟩ := hz'
      rw [hh t ν hν]
      refine hfs t ν ?_
      by_contra hcon
      push Not at hcon
      exact hz ⟨(t, ν), ⟨mem_univ _, abs_le.1 hcon.le⟩, rfl⟩
    · exact dif_neg hz'
  refine ⟨h, ?_, hh, fun z hz => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tubΨ c '' (univ ×ˢ Icc (-η') η')
    · obtain ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩ := hz
      have hν' : |ν| < η := (abs_le.2 hν).trans_lt hηη
      have ho := hom t ν hν'.le
      have hinj' : Function.Injective (fderiv ℝ (tubΨ c) (t, ν)) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨x, y⟩ hxy
        have e : fderiv ℝ (tubΨ c) (t, ν) (x, y) = x • fderiv ℝ (tubΨ c) (t, ν) (1, 0) + y • fderiv ℝ (tubΨ c) (t, ν) (0, 1) := by
          rw [← map_smul, ← map_smul, ← map_add]; simp
        rw [e] at hxy
        set a := fderiv ℝ (tubΨ c) (t, ν) (1, 0)
        set b := fderiv ℝ (tubΨ c) (t, ν) (0, 1)
        have r1 := congrArg Complex.re hxy
        have r2 := congrArg Complex.im hxy
        simp at r1 r2
        have hx : x * om a b = 0 := by unfold om; linear_combination b.im * r1 - b.re * r2
        have hy : y * om a b = 0 := by unfold om; linear_combination a.re * r2 - a.im * r1
        rw [(mul_eq_zero.1 hx).resolve_right ho.ne', (mul_eq_zero.1 hy).resolve_right ho.ne']; rfl
      have hsurj : Function.Surjective (fderiv ℝ (tubΨ c) (t, ν) : (ℝ × ℝ) →ₗ[ℝ] ℂ) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Complex.finrank_real_complex])).1 hinj'
      let e := (LinearEquiv.ofBijective (fderiv ℝ (tubΨ c) (t, ν) : (ℝ × ℝ) →ₗ[ℝ] ℂ) ⟨hinj', hsurj⟩).toContinuousLinearEquiv
      have hee : (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ (tubΨ c) (t, ν) := ContinuousLinearMap.ext fun _ => rfl
      have he : HasFDerivAt (tubΨ c) (e : (ℝ × ℝ) →L[ℝ] ℂ) (t, ν) := by
        rw [hee]; exact (hΨ.differentiable (by simp) (t, ν)).hasFDerivAt
      let φ := hΨ.contDiffAt.toOpenPartialHomeomorph (tubΨ c) he (by simp)
      have hφ : ∀ p, φ p = tubΨ c p := fun p => rfl
      have hmem : (t, ν) ∈ φ.source := hΨ.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
      have hsm : ContDiffAt ℝ ∞ φ.symm (tubΨ c (t, ν)) := by
        exact hΨ.contDiffAt.to_localInverse he (by simp)
      have hsy : φ.symm (tubΨ c (t, ν)) = (t, ν) := φ.left_inv hmem
      have hcomp : ContDiffAt ℝ ∞ (fun z => f (φ.symm z)) (tubΨ c (t, ν)) := hf.contDiffAt.comp _ hsm
      refine hcomp.congr_of_eventuallyEq ?_
      have ht : tubΨ c (t, ν) ∈ φ.target := φ.map_source hmem
      have hν2 : ∀ᶠ z in 𝓝 (tubΨ c (t, ν)), |(φ.symm z).2| < η := by
        have : ContinuousAt (fun z => |(φ.symm z).2|) (tubΨ c (t, ν)) :=
          (continuous_abs.comp continuous_snd).continuousAt.comp (φ.continuousAt_symm ht)
        exact this.eventually (gt_mem_nhds (by change |(φ.symm (tubΨ c (t, ν))).2| < η; rw [hsy]; exact hν'))
      filter_upwards [φ.open_target.mem_nhds ht, hν2] with w hw hw2
      have h1 := φ.right_inv hw
      rw [hφ] at h1
      conv_lhs => rw [← h1]
      exact hh _ _ hw2
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen_compl.mem_nhds hz] with w hw using hzero w hw
  · have : tsupport h ⊆ tubΨ c '' (univ ×ˢ Icc (-η') η') := closure_minimal (fun w hw => by
      by_contra hcon; exact hw (hzero w hcon)) hT
    obtain ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩ := this hz
    exact ⟨t, ν, abs_le.2 hν, rfl⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-- The two sides of a tubular neighbourhood of a closed curve. -/
private theorem tub_side {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {η : ℝ} (hη : 0 < η)
    (hom : ∀ t ν, |ν| ≤ η → 0 < om (fderiv ℝ (tubΨ c) (t, ν) (1, 0)) (fderiv ℝ (tubΨ c) (t, ν) (0, 1)))
    (hinj : ∀ s t μ ν, |μ| ≤ η → |ν| ≤ η → tubΨ c (s, μ) = tubΨ c (t, ν) → μ = ν ∧ ∃ n : ℤ, s = t + n)
    {Ω O : Set ℂ} (hI : Ins (range c) Ω O) : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ t ν, |ν| < η → tubΨ c (t, ν) ∈ Ω → 0 < ς * ν := by
  have hΨ := tub_smooth hc
  have h0 : ∀ t, tubΨ c (t, 0) = c t := fun t => by simp [tubΨ]
  have hdis : ∀ t ν, |ν| < η → ν ≠ 0 → tubΨ c (t, ν) ∉ range c := by
    rintro t ν hν hne ⟨s, hs⟩
    exact hne (hinj t s ν 0 hν.le (by simpa using hη.le) (by rw [h0, hs])).1
  have hconn : ∀ I : Set ℝ, IsPreconnected I → (∀ ν ∈ I, |ν| < η ∧ ν ≠ 0) →
      tubΨ c '' (univ ×ˢ I) ⊆ Ω ∨ tubΨ c '' (univ ×ˢ I) ⊆ O := fun I hIc hIη => by
    refine hI.side ((isPreconnected_univ.prod hIc).image _ hΨ.continuous.continuousOn) (disjoint_left.2 ?_)
    rintro _ ⟨⟨t, ν⟩, ⟨-, hν⟩, rfl⟩
    exact hdis t ν (hIη ν hν).1 (hIη ν hν).2
  have hP := hconn (Ioo 0 η) isPreconnected_Ioo fun ν hν => ⟨by rw [abs_of_pos hν.1]; exact hν.2, hν.1.ne'⟩
  have hM := hconn (Ioo (-η) 0) isPreconnected_Ioo fun ν hν => ⟨by rw [abs_of_neg hν.2]; linarith [hν.1], hν.2.ne⟩
  have hz : ∀ t, tubΨ c (t, 0) ∉ Ω := fun t ht => disjoint_left.1 hI.disjC ht ⟨t, (h0 t).symm⟩
  rcases hP with hP | hP
  · refine ⟨1, Or.inl rfl, fun t ν hν hmem => ?_⟩
    rw [one_mul]
    rcases lt_trichotomy ν 0 with h | h | h
    · exfalso
      rcases hM with hM | hM
      · -- both sides inside: the outside does not accumulate at the curve
        have hc0 : c 0 ∈ closure O := by rw [hI.cl']; exact Or.inr ⟨0, rfl⟩
        have hnh : tubΨ c '' (univ ×ˢ Ioo (-η) η) ∈ 𝓝 (c 0) := by
          have hst : HasStrictFDerivAt (tubΨ c) (fderiv ℝ (tubΨ c) (0, 0)) (0, 0) := hΨ.contDiffAt.hasStrictFDerivAt (by simp)
          have ho := hom 0 0 (by simpa using hη.le)
          have hsurj : (fderiv ℝ (tubΨ c) (0, 0)).range = ⊤ := by
            rw [LinearMap.range_eq_top]
            intro w
            set a := fderiv ℝ (tubΨ c) (0, 0) (1, 0)
            set b := fderiv ℝ (tubΨ c) (0, 0) (0, 1)
            refine ⟨((om a b)⁻¹ * om w b, (om a b)⁻¹ * om a w), ?_⟩
            have e : ∀ x y : ℝ, fderiv ℝ (tubΨ c) (0, 0) (x, y) = x • a + y • b := fun x y => by
              rw [← map_smul, ← map_smul, ← map_add]; simp
            change fderiv ℝ (tubΨ c) (0, 0) (_, _) = w
            rw [e, mul_smul, mul_smul, ← smul_add, ← om_exp, smul_smul, inv_mul_cancel₀ ho.ne', one_smul]
          have := hst.map_nhds_eq_of_surj hsurj
          rw [h0] at this
          rw [← this]
          exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by constructor <;> linarith⟩)
        obtain ⟨z, hzO, hzt⟩ := ((mem_closure_iff_frequently.1 hc0).and_eventually hnh).exists
        obtain ⟨⟨s, μ⟩, ⟨-, hμ⟩, rfl⟩ := hzt
        rcases lt_trichotomy μ 0 with h' | h' | h'
        · exact disjoint_left.1 hI.dj (hM ⟨(s, μ), ⟨mem_univ _, hμ.1, h'⟩, rfl⟩) hzO
        · subst h'; exact disjoint_left.1 hI.disjC' hzO ⟨s, (h0 s).symm⟩
        · exact disjoint_left.1 hI.dj (hP ⟨(s, μ), ⟨mem_univ _, h', hμ.2⟩, rfl⟩) hzO
      · exact disjoint_left.1 hI.dj hmem (hM ⟨(t, ν), ⟨mem_univ _, (abs_lt.1 hν).1, h⟩, rfl⟩)
    · subst h; exact absurd hmem (hz t)
    · exact h
  · refine ⟨-1, Or.inr rfl, fun t ν hν hmem => ?_⟩
    rcases lt_trichotomy ν 0 with h | h | h
    · linarith
    · subst h; exact absurd hmem (hz t)
    · exact absurd (hP ⟨(t, ν), ⟨mem_univ _, h, (abs_lt.1 hν).2⟩, rfl⟩) (disjoint_left.1 hI.dj hmem)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

private theorem inj_orb (F : CF X Φ) {z : ℂ} (hz : X z ≠ 0) (hn : ¬ CPer X Φ z) {s t : ℝ} (h : Φ s z = Φ t z) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact hn ⟨hz, t - s, by linarith, F.eq_iff.1 h.symm⟩
  · exact hn ⟨hz, s - t, by linarith, F.eq_iff.1 h⟩

/-- The closed arc of an orbit that joins two zeros. -/
private theorem arc (F : CF X Φ) {z a q : ℂ} (ha : Tendsto (fun t => Φ (-t) z) atTop (𝓝 a)) (hq : Tendsto (fun t => Φ t z) atTop (𝓝 q)) :
    ∃ G : ℝ → ℂ, Continuous G ∧ G 0 = a ∧ G 1 = q ∧ ∃ θ : ℝ → ℝ, InjOn θ (Ioo 0 1) ∧ θ '' Ioo 0 1 = univ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, G t = Φ (θ t) z := by
  classical
  let θ : ℝ → ℝ := fun t => (1 - t)⁻¹ - t⁻¹
  let G : ℝ → ℂ := fun t => if t ≤ 0 then a else if 1 ≤ t then q else Φ (θ t) z
  have hθc : ContinuousOn θ (Ioo 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.inv₀ (by fun_prop) fun t ht => by linarith [ht.2]) (ContinuousOn.inv₀ (by fun_prop) fun t ht => ht.1.ne')
  have hmono : StrictMonoOn θ (Ioo 0 1) := by
    intro s hs t ht hst
    have h1 : (1 - s)⁻¹ < (1 - t)⁻¹ := inv_strictAnti₀ (by linarith [ht.2]) (by linarith)
    have h2 : t⁻¹ < s⁻¹ := inv_strictAnti₀ hs.1 hst
    simp only [θ]; linarith
  have hθ0 : Tendsto θ (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[>] 0) (𝓝 (1 - 0)⁻¹) :=
      (ContinuousAt.inv₀ (by fun_prop) (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
    exact h1.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
  have hθ1 : Tendsto θ (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun t : ℝ => -t⁻¹) (𝓝[<] 1) (𝓝 (-(1 : ℝ)⁻¹)) :=
      (ContinuousAt.neg (ContinuousAt.inv₀ (by fun_prop) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (by fun_prop : Continuous fun t : ℝ => 1 - t).tendsto 1
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 1 := ht
        exact sub_pos.2 this
    exact (tendsto_inv_nhdsGT_zero.comp h2).atTop_add h1
  have hG : ∀ t ∈ Ioo (0 : ℝ) 1, G t = Φ (θ t) z := fun t ht => by
    simp only [G, if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]
  have hbot : Tendsto (fun t => Φ t z) atBot (𝓝 a) := by
    have := ha.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this
  refine ⟨G, ?_, by simp [G], by simp [G], θ, hmono.injOn, ?_, hG⟩
  · rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact (continuousAt_const (y := a)).congr (by filter_upwards [gt_mem_nhds h] with s hs; simp [G, le_of_lt hs])
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · refine (continuousWithinAt_const (b := a)).congr (fun s hs => ?_) (by simp [G])
        simp [G, le_of_lt (show s < 0 from hs)]
      · have h1 : Tendsto G (𝓝[>] 0) (𝓝 a) := by
          refine (hbot.comp hθ0).congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs using (hG s hs).symm
        have h2 : G 0 = a := by simp [G]
        rw [ContinuousWithinAt, h2]; exact h1
    rcases lt_trichotomy t 1 with h' | rfl | h'
    · have h1 : ContinuousAt (fun t => Φ (θ t) z) t :=
        (F.ct z).continuousAt.comp (hθc.continuousAt (Ioo_mem_nhds h h'))
      exact h1.congr (by filter_upwards [Ioo_mem_nhds h h'] with s hs using (hG s hs).symm)
    · rw [continuousAt_iff_continuous_left'_right']
      have h2 : G 1 = q := by simp [G]
      constructor
      · have h1 : Tendsto G (𝓝[<] 1) (𝓝 q) := by
          refine (hq.comp hθ1).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs using (hG s hs).symm
        rw [ContinuousWithinAt, h2]; exact h1
      · refine (continuousWithinAt_const (b := q)).congr (fun s hs => ?_) h2
        have hs' : (1 : ℝ) < s := hs
        simp [G, hs'.le, not_le.2 (zero_lt_one.trans hs')]
    · exact (continuousAt_const (y := q)).congr (by
        filter_upwards [lt_mem_nhds h'] with s hs
        have hs' : (1 : ℝ) < s := hs
        simp [G, hs'.le, not_le.2 (zero_lt_one.trans hs')])
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨s, hs⟩ := ((hθ0.eventually (eventually_le_atBot y)).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    obtain ⟨t, ht⟩ := ((hθ1.eventually (eventually_ge_atTop y)).and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).exists
    exact isPreconnected_Ioo.intermediate_value hs.2 ht.2 hθc ⟨hs.1, ht.1⟩

end CF

namespace Chart

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ} {q : ℂ} {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ}

/-- the stable set consists of the zero and two orbits -/
private theorem stab_class (h : Chart Φ q ψ l m r) (F : CF X Φ) {z : ℂ} (hz : Tendsto (fun t => Φ t z) atTop (𝓝 q)) :
    z = q ∨ z ∈ F.orb (ψ (0, r / 2)) ∨ z ∈ F.orb (ψ (0, -(r / 2))) := by
  obtain ⟨t, y, hy, he⟩ := (h.on_stab F hz).exists
  have hr2 : 0 < r / 2 := half_pos h.r0
  have h0 : ∀ s, Φ s q = q := fun s => by
    have := h.key 0 0 s (fun _ _ => by simpa using h.r0)
    simpa [h.c] using this
  rcases eq_or_ne y 0 with rfl | hy0
  · left
    rw [h.c] at he
    have := congrArg (Φ (-t)) he
    rwa [F.back, h0] at this
  right
  set s := Real.log (r / 2 / |y|) / m with hs
  have hyp : 0 < |y| := abs_pos.2 hy0
  have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hyp]; linarith)) h.m0.le
  have hse : Real.exp (-m * s) * (r / 2) = |y| := by
    rw [hs, neg_mul, mul_div_cancel₀ _ h.m0.ne', Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    exact div_self h.r0.ne'
  have hf : ∀ w, |w| = r / 2 → Φ s (ψ (0, w)) = ψ (0, Real.exp (-m * s) * w) := fun w hw => by
    rw [h.fwd hs0 (by simpa using h.r0) (by rw [hw]; linarith), mul_zero]
  have hmem : ∀ w, ψ (0, y) = Φ s (ψ (0, w)) → z ∈ F.orb (ψ (0, w)) := fun w hw => ⟨-t + s, by
    change Φ (-t + s) _ = z
    rw [← F.add, ← hw, ← he, F.back]⟩
  rcases lt_or_gt_of_ne hy0 with h1 | h1
  · right; apply hmem
    rw [hf _ (by rw [abs_neg, abs_of_pos hr2]), mul_neg, hse, abs_of_neg h1, neg_neg]
  · left; apply hmem
    rw [hf _ (abs_of_pos hr2), hse, abs_of_pos h1]

private theorem branch_disj (h : Chart Φ q ψ l m r) (F : CF X Φ) : ψ (0, -(r / 2)) ∉ F.orb (ψ (0, r / 2)) := by
  have hr2 : 0 < r / 2 := half_pos h.r0
  have key : ∀ s ≥ 0, ∀ w w' : ℝ, |w| = r / 2 → Φ s (ψ (0, w)) = ψ (0, w') → w' = Real.exp (-m * s) * w := fun s hs w w' hw he => by
    rw [h.fwd hs (by simpa using h.r0) (by rw [hw]; linarith)] at he
    exact (congrArg Prod.snd (ψ.injective he)).symm
  rintro ⟨s, hs⟩
  change Φ s _ = _ at hs
  rcases le_total 0 s with h1 | h1
  · have := key s h1 _ _ (abs_of_pos hr2) hs
    have h2 := mul_pos (Real.exp_pos (-m * s)) hr2
    linarith
  · have := key (-s) (by linarith) (-(r / 2)) (r / 2) (by rw [abs_neg, abs_of_pos hr2]) (by rw [← hs, F.back])
    have h2 := mul_pos (Real.exp_pos (-m * -s)) hr2
    linarith

end Chart

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- If both unstable branches of a saddle tend to the closed orbit, its stable branches come from different zeros. -/
private theorem two_src (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) (hCc : IsConnected C) {q : ℂ} (hq : q ∈ Ω)
    {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (hψ : Chart Φ q ψ l m r)
    (hu₁ : Tendsto (fun t => Φ t (ψ (r / 2, 0))) atTop (𝓝ˢ C)) (hu₂ : Tendsto (fun t => Φ t (ψ (-(r / 2), 0))) atTop (𝓝ˢ C))
    {a₁ a₂ : ℂ} (h₁ : Src X Φ a₁) (ha₁ : a₁ ∈ Ω) (hs₁ : Tendsto (fun t => Φ (-t) (ψ (0, r / 2))) atTop (𝓝 a₁))
    (hs₂ : Tendsto (fun t => Φ (-t) (ψ (0, -(r / 2)))) atTop (𝓝 a₂)) (hqa : q ≠ a₁) : a₁ ≠ a₂ := by
  rintro rfl
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  have hra : |r / 2| < r := by rw [abs_of_pos hr2]; linarith
  have hra' : |-(r / 2)| < r := by rw [abs_neg]; exact hra
  set z₁ := ψ (0, r / 2) with hz₁
  set z₂ := ψ (0, -(r / 2)) with hz₂
  have hz₁q : z₁ ≠ q := fun he => hr2.ne' (by rw [hz₁, ← hψ.c] at he; exact congrArg Prod.snd (ψ.injective he))
  have hz₂q : z₂ ≠ q := fun he => (neg_lt_zero.2 hr2).ne (by rw [hz₂, ← hψ.c] at he; exact congrArg Prod.snd (ψ.injective he))
  have hf₁ := hψ.stab hra
  have hf₂ := hψ.stab hra'
  have hX₁ := F.reg_of_lim hz₁q (σ := fun t => t) hf₁
  have hX₂ := F.reg_of_lim hz₂q (σ := fun t => t) hf₂
  have hz₁Ω := F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => t) hf₁
  have hz₂Ω := F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => t) hf₂
  have hq0 : X q = 0 := F.zero_of_fix fun s => by
    have := hψ.key 0 0 s (fun _ _ => by simpa using hψ.r0)
    simpa [hψ.c] using this
  have ha0 := h₁.z
  -- the closed curve
  obtain ⟨G₁, hc₁, h10, h11, θ₁, hi₁, hr₁, hG₁⟩ := F.arc hs₁ hf₁
  obtain ⟨G₂, hc₂, h20, h21, θ₂, hi₂, hr₂, hG₂⟩ := F.arc hs₂ hf₂
  let g : ℝ → ℂ := fun t => if t ≤ 1 / 2 then G₁ (2 * t) else G₂ (2 - 2 * t)
  have hgc : Continuous g := by
    refine Continuous.if_le (hc₁.comp (by fun_prop)) (hc₂.comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
    have ht' : t = 1 / 2 := ht
    subst ht'
    norm_num [h11, h21]
  have hg0 : g 0 = a₁ := by simp [g, h10]
  have hg1 : g 1 = a₁ := by norm_num [g, h20]
  have hgh : g (1 / 2) = q := by norm_num [g, h11]
  have hgl : ∀ t, 0 < t → t < 1 / 2 → g t = Φ (θ₁ (2 * t)) z₁ := fun t h0 h1 => by
    simp only [g, if_pos h1.le]; exact hG₁ _ ⟨by linarith, by linarith⟩
  have hgr : ∀ t, 1 / 2 < t → t < 1 → g t = Φ (θ₂ (2 - 2 * t)) z₂ := fun t h0 h1 => by
    simp only [g, if_neg (not_le.2 h0)]; exact hG₂ _ ⟨by linarith, by linarith⟩
  have e1 : ∀ s, Φ s z₁ ≠ a₁ := fun s he => F.ne_zero hX₁ s (he ▸ ha0)
  have e2 : ∀ s, Φ s z₁ ≠ q := fun s he => F.ne_zero hX₁ s (he ▸ hq0)
  have e3 : ∀ s, Φ s z₂ ≠ a₁ := fun s he => F.ne_zero hX₂ s (he ▸ ha0)
  have e4 : ∀ s, Φ s z₂ ≠ q := fun s he => F.ne_zero hX₂ s (he ▸ hq0)
  have e5 : ∀ s t, Φ s z₁ ≠ Φ t z₂ := fun s t he =>
    disjoint_left.1 (F.orb_disj (hψ.branch_disj F)) ⟨s, rfl⟩ ⟨t, he.symm⟩
  have hginj : InjOn g (Ico 0 1) := by
    have cls : ∀ t ∈ Ico (0 : ℝ) 1, t = 0 ∨ (0 < t ∧ t < 1 / 2) ∨ t = 1 / 2 ∨ (1 / 2 < t ∧ t < 1) := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact Or.inl h.symm
      rcases lt_trichotomy t (1 / 2) with h' | h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr ⟨h', ht.2⟩))
    intro s hs t ht hst
    rcases cls s hs with rfl | ⟨s1, s2⟩ | rfl | ⟨s1, s2⟩ <;> rcases cls t ht with rfl | ⟨t1, t2⟩ | rfl | ⟨t1, t2⟩
    · rfl
    · rw [hg0, hgl t t1 t2] at hst; exact absurd hst.symm (e1 _)
    · rw [hg0, hgh] at hst; exact absurd hst.symm hqa
    · rw [hg0, hgr t t1 t2] at hst; exact absurd hst.symm (e3 _)
    · rw [hg0, hgl s s1 s2] at hst; exact absurd hst (e1 _)
    · rw [hgl s s1 s2, hgl t t1 t2] at hst
      have := hi₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (F.inj_orb hX₁ (h.no _ hz₁Ω) hst)
      linarith
    · rw [hgh, hgl s s1 s2] at hst; exact absurd hst (e2 _)
    · rw [hgl s s1 s2, hgr t t1 t2] at hst; exact absurd hst (e5 _ _)
    · rw [hg0, hgh] at hst; exact absurd hst hqa
    · rw [hgh, hgl t t1 t2] at hst; exact absurd hst.symm (e2 _)
    · rfl
    · rw [hgh, hgr t t1 t2] at hst; exact absurd hst.symm (e4 _)
    · rw [hg0, hgr s s1 s2] at hst; exact absurd hst (e3 _)
    · rw [hgr s s1 s2, hgl t t1 t2] at hst; exact absurd hst.symm (e5 _ _)
    · rw [hgh, hgr s s1 s2] at hst; exact absurd hst (e4 _)
    · rw [hgr s s1 s2, hgr t t1 t2] at hst
      have := hi₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (F.inj_orb hX₂ (h.no _ hz₂Ω) hst)
      linarith
  let c : ℝ → ℂ := g ∘ Int.fract
  have hcc : Continuous c := hgc.continuousOn.comp_fract'' (by rw [hg0, hg1])
  obtain ⟨Ω', O', hI⟩ := ins_exists c 1 one_pos hcc (fun t => by simp [c]) (fun s t hst => by
    have h1 := hginj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ hst
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h1
    exact ⟨n, by linarith⟩)
  -- the range of the curve
  have hrange : range c = {a₁} ∪ F.orb z₁ ∪ {q} ∪ F.orb z₂ := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      have ht := Int.fract_nonneg t
      have ht' := Int.fract_lt_one t
      change g (Int.fract t) ∈ _
      rcases eq_or_lt_of_le ht with h | h
      · rw [← h, hg0]; exact Or.inl (Or.inl (Or.inl rfl))
      rcases lt_trichotomy (Int.fract t) (1 / 2) with h' | h' | h'
      · rw [hgl _ h h']; exact Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))
      · rw [h', hgh]; exact Or.inl (Or.inr rfl)
      · rw [hgr _ h' ht']; exact Or.inr ⟨_, rfl⟩
    · have hcg : ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ range c := fun t ht => ⟨t, by simp only [c, Function.comp, Int.fract_eq_self.2 ht]⟩
      rintro w (((rfl | ⟨s, rfl⟩) | rfl) | ⟨s, rfl⟩)
      · rw [← hg0]; exact hcg 0 (by norm_num)
      · obtain ⟨t, ht, hts⟩ := (hr₁ ▸ mem_univ s : s ∈ θ₁ '' Ioo 0 1)
        have := hgl (t / 2) (by linarith [ht.1]) (by linarith [ht.2])
        rw [mul_div_cancel₀ _ (two_ne_zero), hts] at this
        change Φ s z₁ ∈ _
        rw [← this]; exact hcg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [← hgh]; exact hcg _ (by norm_num)
      · obtain ⟨t, ht, hts⟩ := (hr₂ ▸ mem_univ s : s ∈ θ₂ '' Ioo 0 1)
        have := hgr (1 - t / 2) (by linarith [ht.2]) (by linarith [ht.1])
        rw [show 2 - 2 * (1 - t / 2) = t by ring, hts] at this
        change Φ s z₂ ∈ _
        rw [← this]; exact hcg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hJΩ : range c ⊆ Ω := by
    rw [hrange]
    refine union_subset (union_subset (union_subset ?_ (F.orb_sub (F.hΩi h) hz₁Ω)) ?_) (F.orb_sub (F.hΩi h) hz₂Ω)
    · rintro _ rfl; exact ha₁
    · rintro _ rfl; exact hq
  have hJi : ∀ t, ∀ x ∈ range c, Φ t x ∈ range c := by
    rw [hrange]
    rintro t x (((rfl | hx) | rfl) | hx)
    · rw [F.fix ha0]; exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (F.orb_inv _ t x hx)))
    · rw [F.fix hq0]; exact Or.inl (Or.inr rfl)
    · exact Or.inr (F.orb_inv _ t x hx)
  -- the closed orbit is outside the curve
  have hCO : C ⊆ O' := by
    intro x hx
    rcases hI.tri x with h1 | h1 | h1
    · exact absurd hx (disjoint_left.1 h.I.disjC (h.I.nest_open hI (hJΩ.trans subset_closure) h1))
    · exact absurd hx (disjoint_left.1 h.I.disjC (hJΩ h1))
    · exact h1
  have hOi := F.out_inv hI hJi
  have hw : ∀ w, Tendsto (fun t => Φ t w) atTop (𝓝ˢ C) → w ∈ O' := fun w hw => by
    obtain ⟨t, ht⟩ := (hw.eventually (hI.o'.mem_nhdsSet.2 hCO)).exists
    exact (F.mem_iff hOi).1 ht
  have hp := hψ.pass F hI.o' hOi (hw _ hu₁) (hw _ hu₂) (Q := q) (by simp only [F.fix hq0]; exact tendsto_const_nhds)
  have hqc : q ∈ closure Ω' := by
    rw [hI.cl, hrange]; exact Or.inr (Or.inl (Or.inr rfl))
  obtain ⟨z, hz, hz'⟩ := ((mem_closure_iff_frequently.1 hqc).and_eventually hp).exists
  rcases hz' with hz' | hz'
  · exact disjoint_left.1 hI.dj hz hz'
  · refine disjoint_left.1 hI.disjC hz ?_
    rw [hrange]
    rcases hψ.stab_class F hz' with rfl | h1 | h1
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inr h1

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff NNReal

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- An orbit that tends to the closed orbit does not come back: nearby points can only be joined in short time. -/
private theorem noret (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {Q : ℂ} (hQ : Q ∈ Ω) (hQ0 : X Q ≠ 0)
    (hQC : Tendsto (fun t => Φ t Q) atTop (𝓝ˢ C)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (Q, Q), ∀ s, Φ s p.1 = p.2 → |s| < σ := by
  have hd : Disjoint (𝓝 Q) (𝓝ˢ C) := by
    rw [← nhdsSet_singleton]
    exact SeparatedNhds.disjoint_nhdsSet (SeparatedNhds.of_isCompact_isCompact isCompact_singleton h.cptC
      (disjoint_singleton_left.2 (disjoint_left.1 h.I.disjC hQ)))
  obtain ⟨B, hB, U, hU, hBU⟩ := Filter.disjoint_iff.1 hd
  have hst : ∀ᶠ x in 𝓝ˢ C, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ U := eventually_nhdsSet_iff_forall.2 (h.A.stab U hU)
  obtain ⟨V, hVo, hCV, hV⟩ := eventually_nhdsSet_iff_exists.1 hst
  obtain ⟨T, hTV, hT⟩ := ((hQC.eventually (hVo.mem_nhdsSet.2 hCV)).and (eventually_gt_atTop σ)).exists
  have hlate : ∀ᶠ x in 𝓝 Q, x ∈ B ∧ ∀ s ≥ T, Φ s x ∉ B := by
    filter_upwards [hB, h.I.o.mem_nhds hQ, (F.cx T).continuousAt.eventually (hVo.mem_nhds hTV)] with x h1 h2 h3
    refine ⟨h1, fun s hs hsB => ?_⟩
    have := hV _ h3 (F.hΩi h T x h2) (s - T) (by linarith)
    rw [F.add, sub_add_cancel] at this
    exact disjoint_left.1 hBU hsB this
  have hmid : ∀ᶠ q : ℂ × ℂ in 𝓝 (Q, Q), ∀ s ∈ Icc (-T) (-σ) ∪ Icc σ T, Φ s q.1 ≠ q.2 := by
    refine (isCompact_Icc.union isCompact_Icc).eventually_forall_of_forall_eventually fun s hs => ?_
    have hne : Φ s Q ≠ Q := fun he => by
      have := F.inj_orb hQ0 (h.no Q hQ) (he.trans (F.zero Q).symm)
      rcases hs with hs | hs
      · linarith [hs.2]
      · linarith [hs.1]
    have hc : Continuous fun p : (ℂ × ℂ) × ℝ => Φ p.2 p.1.1 - p.1.2 :=
      (F.cont.comp (by fun_prop : Continuous fun p : (ℂ × ℂ) × ℝ => (p.2, p.1.1))).sub (by fun_prop)
    filter_upwards [(hc.tendsto ((Q, Q), s)).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 hne))] with p hp he
    exact hp (sub_eq_zero.2 he)
  have hl2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (Q, Q), (p.1 ∈ B ∧ ∀ s ≥ T, Φ s p.1 ∉ B) ∧ (p.2 ∈ B ∧ ∀ s ≥ T, Φ s p.2 ∉ B) :=
    (continuous_fst.tendsto (Q, Q) |>.eventually hlate).and (continuous_snd.tendsto (Q, Q) |>.eventually hlate)
  filter_upwards [hl2, hmid] with p ⟨h1, h3⟩ h4 s hs
  by_contra hcon
  push Not at hcon
  have a1 : s < T := by
    by_contra h5; push Not at h5
    exact h1.2 s h5 (hs ▸ h3.1)
  have a2 : -T < s := by
    by_contra h5; push Not at h5
    refine h3.2 (-s) (by linarith) ?_
    rw [← hs, F.back]; exact h1.1
  rcases le_abs.1 hcon with h5 | h5
  · exact h4 s (Or.inr ⟨h5, a1.le⟩) hs
  · exact h4 s (Or.inl ⟨a2.le, by linarith⟩) hs

/-- Points near `Q` do not lie on a given orbit that tends to a point different from `Q` backwards and to the closed orbit forwards. -/
private theorem off_orb (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {Q w q : ℂ} (hQ : Q ∈ Ω) (hqQ : q ≠ Q) (hw : Q ∉ F.orb w)
    (h1 : Tendsto (fun t => Φ t w) atTop (𝓝ˢ C)) (h2 : Tendsto (fun t => Φ (-t) w) atTop (𝓝 q)) : ∀ᶠ z in 𝓝 Q, z ∉ F.orb w := by
  have hd : Disjoint (𝓝 Q) (𝓝ˢ C) := by
    rw [← nhdsSet_singleton]
    exact SeparatedNhds.disjoint_nhdsSet (SeparatedNhds.of_isCompact_isCompact isCompact_singleton h.cptC
      (disjoint_singleton_left.2 (disjoint_left.1 h.I.disjC hQ)))
  obtain ⟨B, hB, U, hU, hBU⟩ := Filter.disjoint_iff.1 hd
  obtain ⟨B', hB', U', hU', hBU'⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hqQ.symm)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((h1.eventually hU).and (h2.eventually hU'))
  have hcl : IsClosed ((fun t => Φ t w) '' Icc (-T) T) := (isCompact_Icc.image (F.ct w)).isClosed
  filter_upwards [hB, hB', hcl.isOpen_compl.mem_nhds (fun ⟨t, _, ht⟩ => hw ⟨t, ht⟩)] with z a1 a2 a3
  rintro ⟨t, rfl⟩
  rcases le_total T t with h3 | h3
  · exact disjoint_left.1 hBU a1 (hT t h3).1
  rcases le_total t (-T) with h4 | h4
  · refine disjoint_left.1 hBU' a2 ?_
    have := (hT (-t) (by linarith)).2
    rwa [neg_neg] at this
  · exact a3 ⟨t, ⟨h4, h3⟩, rfl⟩

/-- The two sides of an unstable branch of a saddle that tends to the closed orbit belong to the two sources of the stable branches. -/
private theorem sides (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {q : ℂ} (hq : q ∈ Ω)
    {ψ : ℝ × ℝ ≃ₜ ℂ} {l m r : ℝ} (hψ : Chart Φ q ψ l m r)
    (hu₁ : Tendsto (fun t => Φ t (ψ (r / 2, 0))) atTop (𝓝ˢ C)) (hu₂ : Tendsto (fun t => Φ t (ψ (-(r / 2), 0))) atTop (𝓝ˢ C))
    {a₁ a₂ : ℂ} (h₁ : Src X Φ a₁) (ha₁ : a₁ ∈ Ω) (hs₁ : Tendsto (fun t => Φ (-t) (ψ (0, r / 2))) atTop (𝓝 a₁))
    (h₂ : Src X Φ a₂) (ha₂ : a₂ ∈ Ω) (hs₂ : Tendsto (fun t => Φ (-t) (ψ (0, -(r / 2)))) atTop (𝓝 a₂)) (hqa₁ : q ≠ a₁) (hqa₂ : q ≠ a₂) (hne : a₁ ≠ a₂) :
    ∃ Q a a' : ℂ, ∃ δ > 0, Q ∈ Ω ∧ X Q ≠ 0 ∧ Tendsto (fun t => Φ t Q) atTop (𝓝ˢ C) ∧ Tendsto (fun t => Φ (-t) Q) atTop (𝓝 q) ∧
      Src X Φ a ∧ a ∈ Ω ∧ Src X Φ a' ∧ a' ∈ Ω ∧ a ≠ a' ∧ q ≠ a ∧
      (∀ u, 0 < u → u < δ → Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 a)) ∧
      (∀ u, -δ < u → u < 0 → Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 a')) ∧
      ∀ s u u', |u| < δ → |u'| < δ → Φ s (sec X Q u) = sec X Q u' → s = 0 ∧ u = u' := by
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  have hra : |r / 2| < r := by rw [abs_of_pos hr2]; linarith
  set Q := ψ (r / 2, 0) with hQd
  set w₂ := ψ (-(r / 2), 0) with hw₂
  have hq0 : X q = 0 := F.zero_of_fix fun s => by
    have := hψ.key 0 0 s (fun _ _ => by simpa using hψ.r0)
    simpa [hψ.c] using this
  have hQq : Q ≠ q := fun he => hr2.ne' (by rw [hQd, ← hψ.c] at he; exact congrArg Prod.fst (ψ.injective he))
  have hQb : Tendsto (fun t => Φ (-t) Q) atTop (𝓝 q) := hψ.unst hra
  have hwb : Tendsto (fun t => Φ (-t) w₂) atTop (𝓝 q) := hψ.unst (by rw [abs_neg]; exact hra)
  have hQΩ : Q ∈ Ω := F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => -t) hQb
  have hQ0 : X Q ≠ 0 := F.reg_of_lim hQq (σ := fun t => -t) hQb
  have horb : ∀ x, F.neg.orb x = F.orb x := fun x => by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩; exact ⟨-t, rfl⟩
    · rintro _ ⟨t, rfl⟩; exact ⟨-t, by simp⟩
  have hQw : Q ∉ F.orb w₂ := fun hmem => by
    have h1 := hψ.neg.branch_disj F.neg
    rw [horb] at h1
    apply h1
    change w₂ ∈ F.orb Q
    rw [F.orb_eq hmem]; exact F.mem_orb _
  -- a short flow box
  obtain ⟨g, δ₀, hδ₀, hg, -, -, hbox⟩ := F.box_ball hQ0
  have hgQ : g (0, 0) = Q := by rw [hg]; simp [E, sec_zero, F.zero]
  have hsc : Tendsto (sec X Q) (𝓝 0) (𝓝 Q) := by
    have := (sec_smooth X Q).continuous.tendsto 0; rwa [sec_zero] at this
  -- the basins
  let B₁ := {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 a₁)}
  let B₂ := {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 a₂)}
  have hB₁ : IsOpen B₁ := F.basR_open h h₁
  have hB₂ : IsOpen B₂ := F.basR_open h h₂
  have hBi : ∀ a, ∀ t, ∀ x ∈ {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 a)}, Φ t x ∈ {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 a)} :=
    fun a t x hx => ⟨F.hΩi h t x hx.1, by have := F.neg.tendsto_shift hx.2 (-t); simpa using this⟩
  have hBd : Disjoint B₁ B₂ := disjoint_left.2 fun x hx hx' => hne (tendsto_nhds_unique hx.2 hx'.2)
  have hz₁ : ψ (0, r / 2) ∈ B₁ := ⟨F.lim_mem h.I.o (F.hΩi h) ha₁ (σ := fun t => -t) hs₁, hs₁⟩
  have hz₂ : ψ (0, -(r / 2)) ∈ B₂ := ⟨F.lim_mem h.I.o (F.hΩi h) ha₂ (σ := fun t => -t) hs₂, hs₂⟩
  have hpass := hψ.neg.pass F.neg (hB₁.union hB₂) (fun t x hx => hx.imp (hBi a₁ (-t) x) (hBi a₂ (-t) x)) (Or.inl hz₁) (Or.inr hz₂) hQb
  have hnr := (F.noret h hQΩ hQ0 hu₁ hδ₀)
  have hnr1 : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s, Φ s Q = sec X Q u → |s| < δ₀ :=
    (tendsto_const_nhds.prodMk_nhds hsc : Tendsto (fun u => (Q, sec X Q u)) (𝓝 0) (𝓝 (Q, Q))).eventually hnr
  -- small parameters
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < δ₀ ∧ (sec X Q u ∈ B₁ ∪ B₂ ∨ Tendsto (fun t => Φ (-t) (sec X Q u)) atTop (𝓝 q)) ∧
      sec X Q u ∉ F.orb w₂ ∧ sec X Q u ≠ q ∧ (∀ s, Φ s Q = sec X Q u → |s| < δ₀) :=
    ((continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hδ₀))).and ((hsc.eventually hpass).and
      ((hsc.eventually (F.off_orb h hQΩ hQq.symm hQw hu₂ hwb)).and ((hsc.eventually (isOpen_ne.mem_nhds hQq)).and hnr1)))
  have hunr : ∀ s u u', |s| < δ₀ → |u| < δ₀ → |u'| < δ₀ → Φ s (sec X Q u) = sec X Q u' → s = 0 ∧ u = u' := fun s u u' hs hu hu' he => by
    have := g.injOn (hbox s u hs hu) (hbox 0 u' (by simpa) hu') (by rw [hg, hg]; simp only [E, F.zero]; exact he)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hev2 : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → sec X Q u ∈ B₁ ∪ B₂ := by
    filter_upwards [hev] with u ⟨k1, k2, k3, k4, k5⟩ hu0
    refine k2.resolve_right fun k6 => ?_
    rcases hψ.neg.stab_class F.neg k6 with k7 | k7 | k7
    · exact k4 k7
    · rw [horb] at k7
      obtain ⟨s, hs⟩ := k7
      have hs' : Φ s Q = sec X Q u := hs
      have := hunr s 0 u (k5 s hs') (by simpa) k1 (by rw [sec_zero]; exact hs')
      exact hu0 this.2.symm
    · rw [horb] at k7; exact k3 k7
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.eventually_nhds_iff.1 hev2
  obtain ⟨δ₂, hδ₂, H₂⟩ : ∃ δ₂ > 0, ∀ u u', |u| < δ₂ → |u'| < δ₂ → ∀ s, Φ s (sec X Q u) = sec X Q u' → |s| < δ₀ := by
    have hsc2 : Tendsto (fun p : ℝ × ℝ => (sec X Q p.1, sec X Q p.2)) (𝓝 (0, 0)) (𝓝 (Q, Q)) :=
      (hsc.comp (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ)))).prodMk_nhds (hsc.comp (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))))
    obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.1 (hsc2.eventually hnr)
    exact ⟨d, hd, fun u u' hu hu' s hs => H (y := (u, u')) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact ⟨hu, hu'⟩) s hs⟩
  set δ := min δ₀ (min δ₁ δ₂) with hδd
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have d0 : δ ≤ δ₀ := min_le_left _ _
  have d1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hside : ∀ I : Set ℝ, IsPreconnected I → (∀ u ∈ I, |u| < δ ∧ u ≠ 0) → sec X Q '' I ⊆ B₁ ∨ sec X Q '' I ⊆ B₂ := fun I hI hIδ =>
    (hI.image _ (sec_smooth X Q).continuous.continuousOn).subset_or_subset hB₁ hB₂ hBd (by
      rintro _ ⟨u, hu, rfl⟩
      exact H₁ (by rw [Real.dist_eq, sub_zero]; exact (hIδ u hu).1.trans_le d1) (hIδ u hu).2)
  have hP := hside (Ioo 0 δ) isPreconnected_Ioo fun u hu => ⟨by rw [abs_of_pos hu.1]; exact hu.2, hu.1.ne'⟩
  have hM := hside (Ioo (-δ) 0) isPreconnected_Ioo fun u hu => ⟨by rw [abs_of_neg hu.2]; linarith [hu.1], hu.2.ne⟩
  -- both basins reach the section
  have hacc : ∀ {B : Set ℂ}, IsOpen B → (∀ t, ∀ x ∈ B, Φ t x ∈ B) → ∀ y, |y| = r / 2 → ψ (0, y) ∈ B → Q ∉ B →
      ∃ u, |u| < δ ∧ u ≠ 0 ∧ sec X Q u ∈ B := by
    intro B hB hBi y hy hyB hQB
    have e1 : Tendsto (fun t : ℝ => Real.exp (-l * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [hψ.l0]))
    have e2 : Tendsto (fun t : ℝ => Real.exp (-m * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith [hψ.m0]))
    have c1 : Tendsto (fun t : ℝ => ψ (Real.exp (-l * t) * (r / 2), y)) atTop (𝓝 (ψ (0, y))) :=
      (ψ.continuous.tendsto _).comp ((by simpa using e1.mul_const (r / 2) : Tendsto _ _ (𝓝 (0 : ℝ))).prodMk_nhds tendsto_const_nhds)
    have c2 : Tendsto (fun t : ℝ => ψ (r / 2, Real.exp (-m * t) * y)) atTop (𝓝 Q) :=
      (ψ.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (by simpa using e2.mul_const y : Tendsto _ _ (𝓝 (0 : ℝ))))
    have hU : g '' (ball 0 δ ×ˢ ball 0 δ) ∈ 𝓝 Q := by
      rw [← hgQ]
      exact g.image_mem_nhds (hbox 0 0 (by simpa) (by simpa)) (prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ))
    obtain ⟨t, ⟨k1, k2⟩, k3⟩ := (((c1.eventually (hB.mem_nhds hyB)).and (c2.eventually hU)).and (eventually_ge_atTop 0)).exists
    have k4 := hψ.fwd k3 (x := Real.exp (-l * t) * (r / 2)) (y := y) (by
      rw [← mul_assoc, ← Real.exp_add, show l * t + -l * t = 0 by ring, Real.exp_zero, one_mul]; exact hra) (by rw [hy]; linarith)
    rw [← mul_assoc, ← Real.exp_add, show l * t + -l * t = 0 by ring, Real.exp_zero, one_mul] at k4
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, he⟩ := k2
    have k5 : Φ s (sec X Q u) ∈ B := by
      have : g (s, u) = Φ s (sec X Q u) := by rw [hg]; rfl
      rw [← this, he, ← k4]; exact hBi t _ k1
    have k6 := (F.mem_iff hBi).1 k5
    refine ⟨u, by simpa using hu, ?_, k6⟩
    rintro rfl
    rw [sec_zero] at k6; exact hQB k6
  have hQn : ∀ a, q ≠ a → Q ∉ {x | x ∈ Ω ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 a)} := fun a hqa hmem => hqa (tendsto_nhds_unique hQb hmem.2)
  obtain ⟨u₁, hu1, hu1', hu1B⟩ := hacc hB₁ (hBi a₁) _ (abs_of_pos hr2) hz₁ (hQn a₁ hqa₁)
  obtain ⟨u₂, hu2, hu2', hu2B⟩ := hacc hB₂ (hBi a₂) _ (by rw [abs_neg, abs_of_pos hr2]) hz₂ (hQn a₂ hqa₂)
  have fin : ∀ s u u', |u| < δ → |u'| < δ → Φ s (sec X Q u) = sec X Q u' → s = 0 ∧ u = u' := fun s u u' hu hu' he =>
    hunr s u u' (H₂ u u' (hu.trans_le d2) (hu'.trans_le d2) s he) (hu.trans_le d0) (hu'.trans_le d0) he
  have hin : ∀ {u : ℝ}, |u| < δ → u ≠ 0 → u ∈ Ioo 0 δ ∨ u ∈ Ioo (-δ) 0 := fun {u} hu hu0 => by
    obtain ⟨k1, k2⟩ := abs_lt.1 hu
    rcases lt_or_gt_of_ne hu0 with k | k
    · exact Or.inr ⟨k1, k⟩
    · exact Or.inl ⟨k, k2⟩
  rcases hP with hP | hP <;> rcases hM with hM | hM
  · exfalso
    rcases hin hu2 hu2' with k | k
    · exact disjoint_left.1 hBd (hP ⟨_, k, rfl⟩) hu2B
    · exact disjoint_left.1 hBd (hM ⟨_, k, rfl⟩) hu2B
  · exact ⟨Q, a₁, a₂, δ, hδ, hQΩ, hQ0, hu₁, hQb, h₁, ha₁, h₂, ha₂, hne, hqa₁, fun u k1 k2 => (hP ⟨u, ⟨k1, k2⟩, rfl⟩).2, fun u k1 k2 => (hM ⟨u, ⟨k1, k2⟩, rfl⟩).2, fin⟩
  · exact ⟨Q, a₂, a₁, δ, hδ, hQΩ, hQ0, hu₁, hQb, h₂, ha₂, h₁, ha₁, hne.symm, hqa₂, fun u k1 k2 => (hP ⟨u, ⟨k1, k2⟩, rfl⟩).2, fun u k1 k2 => (hM ⟨u, ⟨k1, k2⟩, rfl⟩).2, fin⟩
  · exfalso
    rcases hin hu1 hu1' with k | k
    · exact disjoint_left.1 hBd hu1B (hP ⟨_, k, rfl⟩)
    · exact disjoint_left.1 hBd hu1B (hM ⟨_, k, rfl⟩)

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace CF

variable {X : ℂ → ℂ} {Φ : ℝ → ℂ → ℂ}

/-- Orbits that tend to a zero of negative trace contract area. -/
private theorem J_zero_lim (F : CF X Φ) {x z : ℂ} (h : Tendsto (fun t => Φ t x) atTop (𝓝 z)) (hz : dv X z < 0) : ∃ t > 0, F.J t x < 1 := by
  set η := -dv X z / 2 with hη
  have hη0 : 0 < η := by simp only [hη]; linarith
  have h1 : ∀ᶠ w in 𝓝 z, dv X w ≤ -η := ((dv_cont F.Xs).continuousAt.eventually (gt_mem_nhds (show dv X z < -η by simp only [hη]; linarith))).mono fun _ h => h.le
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h.eventually h1)
  have h2 : ∀ s ≥ 0, F.J s (Φ t₀ x) ≤ Real.exp (-η * s) := fun s hs => by
    have := F.WJ_decay (W := fun _ => (1 : ℝ)) contDiff_const (fun _ => one_pos) (N := {w | dv X w ≤ -η}) hη0 one_pos (fun z hz => by
      have e : (fun z => (1 : ℝ) • X z) = X := funext fun z => one_smul _ _
      rw [e]; exact hz) (fun _ _ => le_rfl) (x := Φ t₀ x) (fun t ht => by
        change dv X _ ≤ -η
        rw [F.add]; exact ht₀ _ (by linarith)) hs
    simpa using this
  have h3 : Tendsto (fun s : ℝ => Real.exp (-η * s) * F.J t₀ x) atTop (𝓝 (0 * F.J t₀ x)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))).mul_const _
  rw [zero_mul] at h3
  obtain ⟨s, h4, h5⟩ := ((h3.eventually (gt_mem_nhds one_pos)).and (eventually_gt_atTop (max 0 (-t₀)))).exists
  have h6 : 0 < s := (le_max_left _ _).trans_lt h5
  have h7 : -t₀ < s := (le_max_right _ _).trans_lt h5
  refine ⟨s + t₀, by linarith, ?_⟩
  rw [F.J_add]
  exact (mul_le_mul_of_nonneg_right (h2 s h6.le) (F.J_pos _ _).le).trans_lt h4

/-- Orbits that tend to a contracting closed orbit contract area. -/
private theorem J_orb_lim (F : CF X Φ) {p x : ℂ} (hp : CPer X Φ p) {T : ℝ} (hT : 0 < T) (hTp : Φ T p = p) (hJ : F.J T p < 1)
    (h : Tendsto (fun t => Φ t x) atTop (𝓝ˢ (F.orb p))) : ∃ t > 0, F.J t x < 1 := by
  have hC : ∀ y ∈ F.orb p, F.J T y = F.J T p := by
    rintro _ ⟨s, rfl⟩
    have h1 := F.J_add T s p
    have h2 := F.J_add s T p
    rw [add_comm s T, h1, hTp, mul_comm (F.J s p)] at h2
    exact mul_right_cancel₀ (F.J_pos s p).ne' h2
  set lam := (1 + F.J T p) / 2 with hlam
  have hl1 : lam < 1 := by simp only [hlam]; linarith
  have hl0 : 0 < lam := by have := F.J_pos T p; simp only [hlam]; linarith
  have h1 : ∀ᶠ w in 𝓝ˢ (F.orb p), F.J T w ≤ lam := eventually_nhdsSet_iff_forall.2 fun y hy =>
    ((F.Jcont.comp (by fun_prop : Continuous fun y : ℂ => (T, y))).continuousAt.eventually
      (gt_mem_nhds (show F.J T y < lam by rw [hC y hy]; simp only [hlam]; linarith))).mono fun _ h => le_of_lt h
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h.eventually h1)
  set t₁ := max t₀ 1 with ht₁
  have h2 : ∀ n : ℕ, F.J (n * T + t₁) x ≤ lam ^ n * F.J t₁ x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * T + t₁ = T + (n * T + t₁) := by push_cast; ring
      rw [e, F.J_add, pow_succ']
      have h3 := ht₀ (n * T + t₁) (by have : 0 ≤ (n : ℝ) * T := by positivity
                                      linarith [le_max_left t₀ 1])
      calc _ ≤ lam * F.J (n * T + t₁) x := mul_le_mul_of_nonneg_right h3 (F.J_pos _ _).le
        _ ≤ lam * (lam ^ n * F.J t₁ x) := mul_le_mul_of_nonneg_left ih hl0.le
        _ = _ := by ring
  have h3 : Tendsto (fun n : ℕ => lam ^ n * F.J t₁ x) atTop (𝓝 (0 * F.J t₁ x)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl0.le hl1).mul_const _
  rw [zero_mul] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (gt_mem_nhds one_pos)).exists
  exact ⟨n * T + t₁, by have : 0 ≤ (n : ℝ) * T := by positivity
                        linarith [le_max_right t₀ 1], (h2 n).trans_lt hn⟩

/-- The transversal of `sides` meets a compact subset of the basin of the source only at late times. -/
private theorem far (F : CF X Φ) {C Ω O : Set ℂ} (h : Stp X Φ C Ω O) {Q : ℂ} (hQ : Q ∈ Ω) (hQC : Tendsto (fun t => Φ t Q) atTop (𝓝ˢ C))
    {E : Set ℂ} (hE : IsCompact E) (hEΩ : E ⊆ Ω) (hQE : ∀ t, Φ t Q ∉ E) (T : ℝ) :
    ∀ᶠ x in 𝓝 Q, ∀ t ≤ T, Φ (-t) x ∉ E := by
  have hU : Eᶜ ∈ 𝓝ˢ C := hE.isClosed.isOpen_compl.mem_nhdsSet.2 fun z hz hzE => disjoint_left.1 h.I.disjC (hEΩ hzE) hz
  have hst : ∀ᶠ x in 𝓝ˢ C, x ∈ Ω → ∀ t ≥ 0, Φ t x ∈ Eᶜ := eventually_nhdsSet_iff_forall.2 (h.A.stab _ hU)
  obtain ⟨V, hVo, hCV, hV⟩ := eventually_nhdsSet_iff_exists.1 hst
  obtain ⟨T₁, hT₁⟩ := (hQC.eventually (hVo.mem_nhdsSet.2 hCV)).exists
  have hmid : ∀ᶠ x in 𝓝 Q, ∀ s ∈ Icc (-T) T₁, Φ s x ∉ E := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun p : ℂ × ℝ => Φ p.2 p.1 := F.cont.comp (by fun_prop : Continuous fun p : ℂ × ℝ => (p.2, p.1))
    exact (hc.tendsto (Q, s)).eventually (hE.isClosed.isOpen_compl.mem_nhds (hQE s))
  filter_upwards [hmid, h.I.o.mem_nhds hQ, (F.cx T₁).continuousAt.eventually (hVo.mem_nhds hT₁)] with x h1 h2 h3 t ht
  rcases le_total (-t) T₁ with h4 | h4
  · exact h1 (-t) ⟨by linarith, h4⟩
  · have := hV _ h3 (F.hΩi h T₁ x h2) (-t - T₁) (by linarith)
    rw [F.add, sub_add_cancel] at this
    exact this

/-- The planar part of the case of a negative saddle. -/
private theorem neg_case (F : CF X Φ) {p : ℂ} {Ω O : Set ℂ} (h : Stp X Φ (F.orb p) Ω O) {T : ℝ} (hT : 0 < T) (hTp : Φ T p = p) (hJ : F.J T p < 1)
    (hz : ∀ z ∈ Ω, X z = 0 → PSrc X z ∨ NSad X z) {q : ℂ} (hq : q ∈ Ω) (hqs : NSad X q) :
    ∃ a ∈ Ω, PSrc X a ∧ ∃ W : ℂ → ℝ, ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧ ∃ K, IsCompact K ∧ K ⊆ closure Ω ∧ a ∉ K ∧
      (∀ z ∈ K, dv (fun z => W z • X z) z < 0) ∧ ∀ ε > 0, ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧ (∀ z, |h z| < ε) ∧
        ∃ (c : ℝ → ℂ) (Ω' O' : Set ℂ), ContDiff ℝ ∞ c ∧ (∀ t, c (t + 1) = c t) ∧ (∀ s t, c s = c t → ∃ n : ℤ, s = t + n) ∧
          (∀ t, ∃ μ : ℝ, 0 < μ ∧ W (c t) • X (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧ (∀ t, deriv c t ≠ 0) ∧
          range c ⊆ Ω ∧ Ins (range c) Ω' O' ∧ a ∈ Ω' ∧ ∀ z ∈ Ω', W z • X z + (⟨dt h z, -ds h z⟩ : ℂ) = 0 → z = a := by
  classical
  have hp : CPer X Φ p := h.per p (F.mem_orb p)
  have hsrcS : ∀ z, PSrc X z → Src X Φ z := fun z hz => src_of_det F hz.1 (by rw [trace_eq_dv]; exact hz.2.2) hz.2.1
  -- the saddle and its branches
  obtain ⟨ψ, l, m, r, hψ⟩ := F.chart_ex hqs.1 hqs.2.1
  have hq1 := hψ.not_snk F
  have hq2 := hψ.not_src F
  have hr2 : 0 < r / 2 := half_pos hψ.r0
  have hra : |r / 2| < r := by rw [abs_of_pos hr2]; linarith
  have hra' : |-(r / 2)| < r := by rw [abs_neg]; exact hra
  have hne0 : ∀ x y : ℝ, (x, y) ≠ ((0 : ℝ), (0 : ℝ)) → ψ (x, y) ≠ q := fun x y hxy he => hxy (ψ.injective (he.trans hψ.c.symm))
  have hnosnk : ∀ b ∈ Ω, ¬ Snk X Φ b := fun b hb hs => by
    rcases hz b hb hs.zero with h1 | h1
    · exact F.not_snk_src hs (hsrcS b h1)
    · obtain ⟨ψ', l', m', r', h2⟩ := F.chart_ex h1.1 h1.2.1
      exact h2.not_snk F hs
  have hun : ∀ x : ℝ, x ≠ 0 → |x| < r → Tendsto (fun t => Φ t (ψ (x, 0))) atTop (𝓝ˢ (F.orb p)) := fun x hx hxr => by
    have h1 := hψ.unst hxr
    have h2 : ψ (x, 0) ≠ q := hne0 _ _ fun h => hx (congrArg Prod.fst h)
    rcases F.sad_snk h hq hqs.1 hq1 hq2 (F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => -t) h1) (F.reg_of_lim h2 (σ := fun t => -t) h1) h1 with ⟨b, hb, hbs, -⟩ | h3
    · exact absurd hbs (hnosnk b hb)
    · exact h3
  have hst : ∀ y : ℝ, y ≠ 0 → |y| < r → ∃ a ∈ Ω, Src X Φ a ∧ Tendsto (fun t => Φ (-t) (ψ (0, y))) atTop (𝓝 a) := fun y hy hyr => by
    have h1 := hψ.stab hyr
    have h2 : ψ (0, y) ≠ q := hne0 _ _ fun h => hy (congrArg Prod.snd h)
    obtain ⟨a, ha, has, hc⟩ := F.src_sad h hq hqs.1 hq1 hq2 (F.lim_mem h.I.o (F.hΩi h) hq (σ := fun t => t) h1) (F.reg_of_lim h2 (σ := fun t => t) h1) h1
    exact ⟨a, ha, has, hc.2.1⟩
  obtain ⟨a₁, ha₁, hs₁, hb₁⟩ := hst (r / 2) hr2.ne' hra
  obtain ⟨a₂, ha₂, hs₂, hb₂⟩ := hst (-(r / 2)) (neg_ne_zero.2 hr2.ne') hra'
  have hqne : ∀ a, Src X Φ a → q ≠ a := fun a ha he => hq2 (he ▸ ha)
  have hu₁ := hun (r / 2) hr2.ne' hra
  have hu₂ := hun (-(r / 2)) (neg_ne_zero.2 hr2.ne') hra'
  have h12 := F.two_src h (F.orb_conn p) hq hψ hu₁ hu₂ hs₁ ha₁ hb₁ hb₂ (hqne _ hs₁)
  obtain ⟨Q, a, a', δ₀, hδ₀, hQ, hQ0, hQC, hQq, has, ha, -, -, haa', hqa, hpos, hneg, hstr⟩ :=
    F.sides h hq hψ hu₁ hu₂ hs₁ ha₁ hb₁ hs₂ ha₂ hb₂ (hqne _ hs₁) (hqne _ hs₂) h12
  have hap : PSrc X a := (hz a ha has.z).resolve_right fun h1 => by
    obtain ⟨ψ', l', m', r', h2⟩ := F.chart_ex h1.1 h1.2.1
    exact h2.not_src F has
  -- closed transversals around all sources
  set S : Set ℂ := {z | z ∈ Ω ∧ PSrc X z} with hS
  have hSf : S.Finite := h.G.fin.subset fun z hz => ⟨subset_closure hz.1, hz.2.1⟩
  have hcir : ∀ b, ∃ (c₀ : ℝ → ℂ) (D V : Set ℂ), b ∈ S → Cir X Φ b c₀ D ∧ closure D ⊆ Ω ∧ IsOpen V ∧ b ∈ V ∧ closure V ⊆ D ∧ ∀ x ∉ V, ∀ t ≥ 0, Φ t x ∉ V := fun b => by
    by_cases hb : b ∈ S
    · obtain ⟨c₀, D, V, h1⟩ := cir_exists F hb.2.1 (by rw [trace_eq_dv]; exact hb.2.2.2) hb.2.2.1 (h.I.o.mem_nhds hb.1)
      exact ⟨c₀, D, V, fun _ => h1⟩
    · exact ⟨fun _ => 0, ∅, ∅, fun h => absurd h hb⟩
  choose c₀ D V hcV using hcir
  have haS : a ∈ S := ⟨ha, hap⟩
  obtain ⟨hC, hDΩ, -, haV, hVD, -⟩ := hcV a haS
  have hbasD : ∀ b ∈ S, ∀ x ∈ closure (V b), Tendsto (fun t => Φ (-t) x) atTop (𝓝 b) := fun b hb x hx => (hcV b hb).1.bk x ((hcV b hb).2.2.2.2.1 hx)
  set A : Set ℂ := closure Ω \ ⋃ b ∈ S, V b with hA
  have hVo : IsOpen (⋃ b ∈ S, V b) := isOpen_biUnion fun b hb => (hcV b hb).2.2.1
  have hAc : IsCompact A := h.I.cpt.diff hVo
  have hAi : ∀ t ≥ 0, ∀ x ∈ A, Φ t x ∈ A := fun t ht x hx => ⟨F.inv_closure (F.hΩi h) t x hx.1, fun h1 => by
    obtain ⟨b, hb, h2⟩ := mem_iUnion₂.1 h1
    exact (hcV b hb).2.2.2.2.2 x (fun h3 => hx.2 (mem_biUnion hb h3)) t ht h2⟩
  have hAJ : ∀ x ∈ A, ∃ t > 0, F.J t x < 1 := fun x hx => by
    have hx1 := hx.1
    rw [h.I.cl] at hx1
    rcases hx1 with hx1 | ⟨s, rfl⟩
    · rcases F.hfw h hx1 with ⟨z, hzΩ, hz0, hzt⟩ | h1
      · rcases hz z hzΩ hz0 with h2 | h2
        · have h3 := F.hsrcne (hsrcS z h2) hzt
          exact absurd (mem_biUnion (show z ∈ S from ⟨hzΩ, h2⟩) ((hcV z ⟨hzΩ, h2⟩).2.2.2.1)) (h3 ▸ hx.2)
        · exact F.J_zero_lim hzt h2.2.2
      · exact F.J_orb_lim hp hT hTp hJ h1
    · refine F.J_orb_lim hp hT hTp hJ ?_
      have : ∀ t, Φ t (Φ s p) ∈ F.orb p := fun t => F.orb_inv p t _ ⟨s, rfl⟩
      exact tendsto_iff_forall_eventually_mem.2 fun U hU => Eventually.of_forall fun t => subset_of_mem_nhdsSet hU (this t)
  obtain ⟨W, hW, hW0, hWd⟩ := F.weight hAc hAi hAJ
  -- bounds on `A`
  have hAne : A.Nonempty := ⟨p, by rw [h.I.cl]; exact Or.inr (F.mem_orb p), fun h1 => by
    obtain ⟨b, hb, h2⟩ := mem_iUnion₂.1 h1
    exact disjoint_left.1 h.I.disjC ((hcV b hb).2.1 (subset_closure ((hcV b hb).2.2.2.2.1 (subset_closure h2)))) (F.mem_orb p)⟩
  obtain ⟨w₁, hw₁, hmax⟩ := hAc.exists_isMaxOn hAne (dv_cont (hW.smul F.Xs)).continuousOn
  obtain ⟨w₂, hw₂, hmax2⟩ := hAc.exists_isMaxOn hAne hW.continuous.continuousOn
  set N : Set ℂ := Ω ∩ (⋃ b ∈ S, closure (V b))ᶜ with hN
  have hclV : IsClosed (⋃ b ∈ S, closure (V b)) := hSf.isClosed_biUnion fun _ _ => isClosed_closure
  have hNo : IsOpen N := h.I.o.inter hclV.isOpen_compl
  have hNA : N ⊆ A := fun x hx => ⟨subset_closure hx.1, fun h1 => by
    obtain ⟨b, hb, h2⟩ := mem_iUnion₂.1 h1
    exact hx.2 (mem_biUnion hb (subset_closure h2))⟩
  have hNb : ∀ x ∈ Ω, (∀ b ∈ S, x ∉ closure (V b)) → x ∈ N := fun x hx h1 => ⟨hx, fun h2 => by
    obtain ⟨b, hb, h3⟩ := mem_iUnion₂.1 h2; exact h1 b hb h3⟩
  -- the strip
  have hQN : Q ∈ N := hNb Q hQ fun b hb h1 => by
    have := tendsto_nhds_unique hQq (hbasD b hb Q h1)
    exact hqne b (hsrcS b hb.2) this
  obtain ⟨δ₁, hδ₁, htr⟩ := Metric.eventually_nhds_iff.1 ((trv_cont F.Xs.continuous Q).continuousAt.eventually (lt_mem_nhds (trv_zero hQ0)))
  set δ := min δ₀ δ₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hδ₁
  have d0 : δ ≤ δ₀ := min_le_left _ _
  have d1 : δ ≤ δ₁ := min_le_right _ _
  have hStrip : Strip X Φ Q δ := ⟨hδ0, fun u hu => htr (by rw [Real.dist_eq, sub_zero]; exact hu.trans_le d1),
    fun s u u' h1 h2 h3 => hstr s u u' (h1.trans_le d0) (h2.trans_le d0) h3⟩
  obtain ⟨e, he, hbox⟩ : ∃ e > 0, ∀ s y, |s| < e → |y| < e → F.E Q (s, y) ∈ N := by
    have h1 : F.E Q (0, 0) = Q := by simp [E, sec_zero, F.zero]
    have h2 : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), F.E Q z ∈ N := (F.E_smooth Q).continuous.continuousAt.eventually (by rw [h1]; exact hNo.mem_nhds hQN)
    obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨e, he, fun s y hs hy => H (by rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact ⟨hs, hy⟩)⟩
  have hnotE : ∀ t, Φ t Q ∉ range (c₀ a) := by
    rintro t ⟨θ, hθ⟩
    have h1 := F.P_bas hC (-t, θ)
    simp only [P] at h1
    rw [hθ, F.back] at h1
    exact hqa (tendsto_nhds_unique hQq h1)
  have hEc : IsCompact (range (c₀ a)) := by
    refine (hC.b.isCompact_closure).of_isClosed_subset ?_ (by rw [hC.cl]; exact subset_union_right)
    have : range (c₀ a) = closure (D a) \ D a := by rw [hC.cl, union_diff_cancel_left]; exact fun x hx => disjoint_left.1 hC.dj hx.1 hx.2
    rw [this]; exact isClosed_closure.sdiff hC.o
  have hEΩ : range (c₀ a) ⊆ Ω := fun x hx => hDΩ (by rw [hC.cl]; exact Or.inr hx)
  have hsc : Tendsto (sec X Q) (𝓝[>] 0) (𝓝 Q) := by
    have := (sec_smooth X Q).continuous.tendsto 0; rw [sec_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine ⟨a, ha, hap, W, hW, hW0, A, hAc, diff_subset, fun h1 => h1.2 (mem_biUnion haS haV), hWd, fun ε hε => ?_⟩
  obtain ⟨c, Ω', O', hc, hcp, hci, hcd, hc0, hct, hco, hcN, hcI, haΩ', hzΩ'⟩ := F.loop_ex hC hStrip
    (fun u h1 h2 => hpos u h1 (h2.trans_le d0)) (fun u h1 h2 h3 => by
      rcases h2.lt_or_eq with h4 | h4
      · exact haa' (tendsto_nhds_unique h3 (hneg u (by linarith) h4))
      · rw [h4, sec_zero] at h3; exact hqa (tendsto_nhds_unique hQq h3))
    (fun T => hsc.eventually (F.far h hQ hQC hEc hEΩ hnotE T)) hW hW0 (N := N) (c₁ := -dv (fun z => W z • X z) w₁) (C₁ := W w₂)
    (by linarith [hWd w₁ hw₁]) (hW0 _) (fun z hz => by rw [neg_neg]; exact hmax (hNA hz)) (fun z hz => hmax2 (hNA hz))
    (fun θ t ht => hNb _ (F.hΩi h t _ (hEΩ ⟨θ, rfl⟩)) fun b hb h1 => by
      have h2 := tendsto_nhds_unique (F.P_bas hC (t, θ)) (hbasD b hb _ h1)
      subst h2
      have h3 := hVD h1
      rcases ht.lt_or_eq with h4 | h4
      · exact hC.pos θ t h4 (subset_closure h3)
      · rw [← h4, F.zero] at h3; exact disjoint_left.1 hC.dj h3 ⟨θ, rfl⟩)
    (σ := e / 4) (d := min (e / 2) (δ / 2)) (by positivity) (by positivity) ((min_le_right _ _).trans_lt (by linarith))
    (fun s y hs hy => hbox s y (by linarith) (by linarith [min_le_left (e / 2) (δ / 2)])) (ε := ε / 8) (by positivity)
  obtain ⟨g, hg, hgs, hgε, hgc, hgz⟩ := loop_leaf (Z := fun z => W z • X z) (hW.smul F.Xs) hc hcp hci hcd hc0 hct (ε := ε / 8) (by positivity) hco hNo hcN hcI
  refine ⟨g, hg, hgs.trans hNA, fun z => by have := hgε z; linarith, c, Ω', O', hc, hcp, hci, hgc, hcd, hcN.trans inter_subset_left, hcI, haΩ', fun z hz h0 => ?_⟩
  by_cases h1 : z ∈ tsupport g
  · exact absurd h0 (hgz z hz h1)
  · refine hzΩ' z hz ?_
    have h2 : fderiv ℝ g z = 0 := image_eq_zero_of_notMem_tsupport fun h3 => h1 (tsupport_fderiv_subset ℝ h3)
    have h3 : (⟨dt g z, -ds g z⟩ : ℂ) = 0 := by apply Complex.ext <;> simp [dt, ds, h2]
    rw [h3, add_zero] at h0
    exact (smul_eq_zero.1 h0).resolve_left (hW0 z).ne'

end CF

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

private theorem nc_aux (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (hJ : LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) < 1)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (hz : ∀ z ∈ Ω, X z = 0 →
      (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im < 0))
    (hno : ∀ y ∈ Ω, X y ≠ 0 → ∀ a ∈ Ω, ∀ b ∈ Ω, X a = 0 → LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → X b = 0 →
      LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 → ¬ (Tendsto (fun t => Φ t y) atBot (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b)))
    (q : ℂ) (hq : q ∈ Ω) (hq0 : X q = 0) (hqd : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ a ∈ Ω, X a = 0 ∧ 0 < LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) ∧ ∃ (W : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧
      IsCompact K ∧ K ⊆ closure Ω ∧ a ∉ K ∧
      (∀ z ∈ K, (fderiv ℝ (fun w => W w • X w) z 1).re + (fderiv ℝ (fun w => W w • X w) z Complex.I).im < 0) ∧
      ∀ ε > 0, ∃ (h : ℂ → ℝ) (c : ℝ → ℂ) (Ω' : Set ℂ), ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧ (∀ z, |h z| < ε) ∧
        ContDiff ℝ ∞ c ∧ (∀ t, c (t + 1) = c t) ∧ (∀ s t, c s = c t → ∃ n : ℤ, s = t + n) ∧ (∀ t, deriv c t ≠ 0) ∧
        (∀ t, ∃ μ : ℝ, 0 < μ ∧ W (c t) • X (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
        range c ⊆ Ω ∧ IsOpen Ω' ∧ IsConnected Ω' ∧ Ω' ⊆ Ω ∧ frontier Ω' = range c ∧ a ∈ Ω' ∧
        ∀ z ∈ Ω', W z • X z + (⟨dt h z, -ds h z⟩ : ℂ) = 0 → z = a := by
  have F := CF.of hX hXc hΦ0 hΦ
  have hper : CPer X Φ p := ⟨hp, T, hT, hpT⟩
  obtain ⟨Ω₀, O₀, hI₀⟩ := F.ins hper
  have hI : Ins (F.orb p) Ω O₀ := hI₀.of_fr hΩ hΩc hΩb hΩf
  have hzΩ : ∀ z ∈ closure Ω, X z = 0 → z ∈ Ω := fun z hz h0 => by
    rw [hI.cl] at hz
    exact hz.resolve_right fun h1 => (F.per_orb hper h1).1 h0
  have hnd : ∀ z ∈ Ω, X z = 0 → LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ≠ 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im ≠ 0 := fun z hz' h0 => by
    rcases hz z hz' h0 with h | h
    · exact ⟨h.1.ne', h.2.ne'⟩
    · exact ⟨h.1.ne, h.2.ne⟩
  have hG := F.good_of hΩ (F.in_inv hI (F.orb_inv p)) hzΩ (zero_fin hX hI.cpt hzΩ fun z hz h0 => (hnd z hz h0).1) hnd hno
  have hcl' : ∀ x ∈ Ω, ¬ CPer X Φ x := fun x hx ⟨h1, T, h2, h3⟩ => hcl x hx h1 T h2 h3
  have hJ' : F.J T p < 1 := by rw [F.J_det]; exact hJ
  have hS : Stp X Φ (F.orb p) Ω O₀ := ⟨hI, fun y hy => F.per_orb hper hy, F.orb_inv p, hG, hcl', F.att_of_J hper hI hcl' hT hpT hJ'⟩
  have hkinds : ∀ z ∈ Ω, X z = 0 → PSrc X z ∨ NSad X z := fun z hz' h0 => (hz z hz' h0).imp (fun h => ⟨h0, h.1, h.2⟩) fun h => ⟨h0, h.1, h.2⟩
  have hqs : NSad X q := (hkinds q hq hq0).resolve_left fun h => by linarith [h.2.1]
  obtain ⟨a, ha, haS, W, hW, hW0, K, hK, hKΩ, haK, hKd, H1⟩ := F.neg_case hS hT hpT hJ' hkinds hq hqs
  refine ⟨a, ha, haS.1, haS.2.1, W, K, hW, hW0, hK, hKΩ, haK, hKd, fun ε hε => ?_⟩
  obtain ⟨g, hg, hgK, hgε, c, Ω₂, O₂, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := H1 ε hε
  exact ⟨g, c, Ω₂, hg, hgK, hgε, c1, c2, c3, c5, c4, c6, c7.o, c7.c, hI.nest_open c7 (c6.trans subset_closure), c7.fr, c8, c9⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (hJ : LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) < 1)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (hz : ∀ z ∈ Ω, X z = 0 →
      (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im < 0))
    (hno : ∀ y ∈ Ω, X y ≠ 0 → ∀ a ∈ Ω, ∀ b ∈ Ω, X a = 0 → LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → X b = 0 →
      LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 → ¬ (Tendsto (fun t => Φ t y) atBot (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b)))
    (q : ℂ) (hq : q ∈ Ω) (hq0 : X q = 0) (hqd : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ a ∈ Ω, X a = 0 ∧ 0 < LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) ∧ ∃ (W : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧
      IsCompact K ∧ K ⊆ closure Ω ∧ a ∉ K ∧
      (∀ z ∈ K, (fderiv ℝ (fun w => W w • X w) z 1).re + (fderiv ℝ (fun w => W w • X w) z Complex.I).im < 0) ∧
      ∀ ε > 0, ∃ (h : ℂ → ℝ) (c : ℝ → ℂ) (Ω' : Set ℂ), ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧ (∀ z, |h z| < ε) ∧
        ContDiff ℝ ∞ c ∧ (∀ t, c (t + 1) = c t) ∧ (∀ s t, c s = c t → ∃ n : ℤ, s = t + n) ∧ (∀ t, deriv c t ≠ 0) ∧
        (∀ t, ∃ μ : ℝ, 0 < μ ∧ W (c t) • X (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
        range c ⊆ Ω ∧ IsOpen Ω' ∧ IsConnected Ω' ∧ Ω' ⊆ Ω ∧ frontier Ω' = range c ∧ a ∈ Ω' ∧
        ∀ z ∈ Ω', W z • X z + (⟨dt h z, -ds h z⟩ : ℂ) = 0 → z = a :=
  nc_aux X hX hXc Φ hΦ0 hΦ p hp T hT hpT hJ Ω hΩ hΩc hΩb hΩf hcl hz hno q hq hq0 hqd

end

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- A closed leaf around a single source. Let `Φ` be the flow of a smooth compactly supported planar field `X`, and `Ω` the bounded domain whose frontier is an area
contracting closed orbit, without closed orbits in `Ω`. Suppose the zeros in `Ω` are sources with positive divergence or saddles with negative divergence, there is
at least one saddle, and no orbit connects saddles. Then there are a source `a`, a weight `W > 0` and a compact `K ⊆ closure Ω` without `a` on which the divergence of
`W • X` is negative, such that for every `ε > 0` some `h` with support in `K` and `|h| < ε` makes a smooth embedded closed curve in `Ω` a leaf of
`W • X + (∂ₜh, -∂ₛh)`, and `a` is the only zero of this field in the domain bounded by the curve. -/
theorem exists_exact_change_closed_leaf_single_zero (X : ℂ → ℂ) (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (p : ℂ) (hp : X p ≠ 0) (T : ℝ) (hT : 0 < T) (hpT : Φ T p = p)
    (hJ : LinearMap.det (fderiv ℝ (Φ T) p : ℂ →ₗ[ℝ] ℂ) < 1)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω) (hΩf : frontier Ω = range fun t => Φ t p)
    (hcl : ∀ x ∈ Ω, X x ≠ 0 → ∀ T > 0, Φ T x ≠ x)
    (hz : ∀ z ∈ Ω, X z = 0 →
      (0 < LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) ∧ 0 < (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im) ∨
      (LinearMap.det (fderiv ℝ X z : ℂ →ₗ[ℝ] ℂ) < 0 ∧ (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im < 0))
    (hno : ∀ y ∈ Ω, X y ≠ 0 → ∀ a ∈ Ω, ∀ b ∈ Ω, X a = 0 → LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) < 0 → X b = 0 →
      LinearMap.det (fderiv ℝ X b : ℂ →ₗ[ℝ] ℂ) < 0 → ¬ (Tendsto (fun t => Φ t y) atBot (𝓝 a) ∧ Tendsto (fun t => Φ t y) atTop (𝓝 b)))
    (q : ℂ) (hq : q ∈ Ω) (hq0 : X q = 0) (hqd : LinearMap.det (fderiv ℝ X q : ℂ →ₗ[ℝ] ℂ) < 0) :
    ∃ a ∈ Ω, X a = 0 ∧ 0 < LinearMap.det (fderiv ℝ X a : ℂ →ₗ[ℝ] ℂ) ∧ ∃ (W : ℂ → ℝ) (K : Set ℂ), ContDiff ℝ ∞ W ∧ (∀ z, 0 < W z) ∧
      IsCompact K ∧ K ⊆ closure Ω ∧ a ∉ K ∧
      (∀ z ∈ K, (fderiv ℝ (fun w => W w • X w) z 1).re + (fderiv ℝ (fun w => W w • X w) z Complex.I).im < 0) ∧
      ∀ ε > 0, ∃ (h : ℂ → ℝ) (c : ℝ → ℂ) (Ω' : Set ℂ), ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧ (∀ z, |h z| < ε) ∧
        ContDiff ℝ ∞ c ∧ (∀ t, c (t + 1) = c t) ∧ (∀ s t, c s = c t → ∃ n : ℤ, s = t + n) ∧ (∀ t, deriv c t ≠ 0) ∧
        (∀ t, ∃ μ : ℝ, 0 < μ ∧ W (c t) • X (c t) + (⟨dt h (c t), -ds h (c t)⟩ : ℂ) = μ • deriv c t) ∧
        range c ⊆ Ω ∧ IsOpen Ω' ∧ IsConnected Ω' ∧ Ω' ⊆ Ω ∧ frontier Ω' = range c ∧ a ∈ Ω' ∧
        ∀ z ∈ Ω', W z • X z + (⟨dt h z, -ds h z⟩ : ℂ) = 0 → z = a := by
  first
  | exact _root_.solution X hX hXc Φ hΦ0 hΦ p hp T hT hpT hJ Ω hΩ hΩc hΩb hΩf hcl hz hno q hq hq0 hqd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
