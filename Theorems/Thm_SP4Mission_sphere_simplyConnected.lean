/-
Copyright (c) 2026 Kenta Kitamura. All rights reserved.
Released under Apache 2.0 license; see Research/Poincare/SphereHomotopy-LICENSE.

Ported from https://github.com/KitaKen1/lean-eval-pi-succ-sphere-n-mulequiv-zmod-two
revision de4d09ac3e86a17d4544c1c86839336ec03a4734.
Original modules: SphereClose, Collar, SmoothApprox, MissesPoint, PiLow.
Changes: combine the five required modules and rename Submission to PoincareSphere.
The mathematical argument and original Lean proof are Kenta Kitamura's development.
-/

import Mathlib
import Definitions.Def_SP4Sphere

section


/-!
# Sphere-target homotopy glue

For maps into the unit sphere of a real inner product space `E`, pointwise
non-antipodality lets one build straight-line ("chord") homotopies after
renormalization.  Main results:

* `PoincareSphere.dist_lt_two_of_ne_neg`: two non-antipodal points of the unit sphere are
  at distance `< 2`;
* `PoincareSphere.chordHomotopyRel` / `PoincareSphere.homotopicRel_of_dist_lt_two`: two
  sphere-valued maps that are pointwise at distance `< 2` are homotopic rel any set on
  which they agree, by normalizing the chord between them;
* `PoincareSphere.genLoop_homotopic_of_dist_lt_two`: generalized loops in the sphere that
  are pointwise at distance `< 2` are homotopic rel the cube boundary;
* `PoincareSphere.normalizeMap`: the pointwise normalization of a nonvanishing map into
  `E`, as a map to the unit sphere;
* `PoincareSphere.normalizedRawHomotopyRel`: a sphere-valued map `f` is homotopic rel `S`
  to the normalization of any map `g` into `E` with `dist (f a) (g a) < 1` pointwise
  and `g = f` on `S`.
-/

noncomputable section

open scoped Topology unitInterval RealInnerProductSpace
open Topology.Homotopy Metric

namespace PoincareSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit sphere in a real inner product space. -/
private abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ :=
  Metric.sphere (0 : E) 1

private theorem UnitSphere.norm_coe (v : UnitSphere E) : ‖(v : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp v.2

private theorem UnitSphere.coe_ne_neg_coe {u v : UnitSphere E} (h : u ≠ -v) :
    (u : E) ≠ -(v : E) := fun hc =>
  h (Subtype.ext (hc.trans (coe_neg_sphere v).symm))

/-- Two non-antipodal points of the unit sphere are at distance less than `2`. -/
private theorem dist_lt_two_of_ne_neg (u v : UnitSphere E) (h : u ≠ -v) : dist u v < 2 := by
  have hu : ‖(u : E)‖ = 1 := UnitSphere.norm_coe u
  have hv : ‖(v : E)‖ = 1 := UnitSphere.norm_coe v
  have hne : ⟪(u : E), (v : E)⟫ ≠ -1 := fun hc =>
    UnitSphere.coe_ne_neg_coe h ((inner_eq_neg_one_iff_of_norm_eq_one hu hv).mp hc)
  have hge : -1 ≤ ⟪(u : E), (v : E)⟫ := neg_one_le_real_inner_of_norm_eq_one hu hv
  have hlt : -1 < ⟪(u : E), (v : E)⟫ := lt_of_le_of_ne hge (Ne.symm hne)
  rw [Subtype.dist_eq, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_sub_sq_real, hu, hv]
  nlinarith

/-- A point of the unit sphere is not antipodal to any point at distance less
than `2` from it. -/
private theorem ne_neg_of_dist_lt_two (u v : UnitSphere E) (h : dist u v < 2) : u ≠ -v := by
  rintro rfl
  have hv : ‖(v : E)‖ = 1 := UnitSphere.norm_coe v
  rw [Subtype.dist_eq, coe_neg_sphere, dist_eq_norm] at h
  have : -(v : E) - v = (-2 : ℝ) • (v : E) := by module
  rw [this, norm_smul, Real.norm_eq_abs, hv] at h
  norm_num at h

/-- Normalizing a nonzero vector produces a unit vector. -/
private theorem norm_normalize {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

/-- The chord between two non-antipodal unit vectors does not vanish. -/
private theorem chord_ne_zero {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : u ≠ -w) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (1 - s) • u + s • w ≠ 0 := by
  intro hc
  have hkey : (1 - s) • u = s • (-w) := by
    rw [smul_neg]
    exact add_eq_zero_iff_eq_neg.mp hc
  have hnorm : 1 - s = s := by
    have h1 : ‖(1 - s) • u‖ = ‖s • (-w)‖ := by rw [hkey]
    rw [norm_smul, norm_smul, hu, norm_neg, hw, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg hs0] at h1
    exact h1
  have hsne : s ≠ 0 := by intro h0; rw [h0, sub_zero] at hnorm; norm_num at hnorm
  rw [hnorm] at hkey
  exact h (smul_right_injective E hsne hkey)

section Chord

variable {A : Type*} [TopologicalSpace A]

/-- The chord between two sphere-valued maps, as a continuous map `I × A → E`. -/
private def chordMap (f g : C(A, UnitSphere E)) : C(I × A, E) where
  toFun sa := (1 - (sa.1 : ℝ)) • ((f sa.2 : E)) + (sa.1 : ℝ) • ((g sa.2 : E))
  continuous_toFun := by
    have hf : Continuous fun sa : I × A => (f sa.2 : E) :=
      continuous_subtype_val.comp ((map_continuous f).comp continuous_snd)
    have hg : Continuous fun sa : I × A => (g sa.2 : E) :=
      continuous_subtype_val.comp ((map_continuous g).comp continuous_snd)
    have hs : Continuous fun sa : I × A => (sa.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).smul hf).add (hs.smul hg)

private theorem chordMap_ne_zero (f g : C(A, UnitSphere E)) (h : ∀ a, dist (f a) (g a) < 2)
    (sa : I × A) : chordMap f g sa ≠ 0 :=
  chord_ne_zero (UnitSphere.norm_coe (f sa.2)) (UnitSphere.norm_coe (g sa.2))
    (UnitSphere.coe_ne_neg_coe (ne_neg_of_dist_lt_two _ _ (h sa.2)))
    (sa.1.2.1) (sa.1.2.2)

/-- The normalized-chord homotopy between two sphere-valued maps that are pointwise
at distance `< 2`, rel any set on which they agree. -/
private def chordHomotopyRel (f g : C(A, UnitSphere E)) (h : ∀ a, dist (f a) (g a) < 2)
    (S : Set A) (hS : ∀ a ∈ S, f a = g a) : ContinuousMap.HomotopyRel f g S where
  toFun sa :=
    ⟨‖chordMap f g sa‖⁻¹ • chordMap f g sa,
      mem_sphere_zero_iff_norm.mpr
        (norm_normalize (chordMap_ne_zero f g h sa))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (((map_continuous (chordMap f g)).norm).inv₀ fun sa =>
      norm_ne_zero_iff.mpr (chordMap_ne_zero f g h sa)).smul
        (map_continuous (chordMap f g))
  map_zero_left a := by
    apply Subtype.ext
    show ‖chordMap f g (0, a)‖⁻¹ • chordMap f g (0, a) = ((f a : E))
    have hc : chordMap f g (0, a) = (f a : E) := by
      show (1 - ((0 : I) : ℝ)) • ((f a : E)) + ((0 : I) : ℝ) • ((g a : E)) = (f a : E)
      rw [Set.Icc.coe_zero]
      simp
    rw [hc, UnitSphere.norm_coe (f a)]
    simp
  map_one_left a := by
    apply Subtype.ext
    show ‖chordMap f g (1, a)‖⁻¹ • chordMap f g (1, a) = ((g a : E))
    have hc : chordMap f g (1, a) = (g a : E) := by
      show (1 - ((1 : I) : ℝ)) • ((f a : E)) + ((1 : I) : ℝ) • ((g a : E)) = (g a : E)
      rw [Set.Icc.coe_one]
      simp
    rw [hc, UnitSphere.norm_coe (g a)]
    simp
  prop' s a ha := by
    apply Subtype.ext
    show ‖chordMap f g (s, a)‖⁻¹ • chordMap f g (s, a) = ((f a : E))
    have hc : chordMap f g (s, a) = (f a : E) := by
      show (1 - (s : ℝ)) • ((f a : E)) + (s : ℝ) • ((g a : E)) = (f a : E)
      rw [← hS a ha]
      rw [← add_smul]
      simp
    rw [hc, UnitSphere.norm_coe (f a)]
    simp

/-- Two sphere-valued maps that are pointwise at distance `< 2` are homotopic rel any
set on which they agree. -/
private theorem homotopicRel_of_dist_lt_two (f g : C(A, UnitSphere E))
    (h : ∀ a, dist (f a) (g a) < 2) (S : Set A) (hS : ∀ a ∈ S, f a = g a) :
    f.HomotopicRel g S :=
  ⟨chordHomotopyRel f g h S hS⟩

end Chord

/-- Generalized loops in the unit sphere that are pointwise at distance `< 2` are
homotopic rel the cube boundary. -/
private theorem genLoop_homotopic_of_dist_lt_two {N : Type*} {x : UnitSphere E}
    (p q : Ω^ N (UnitSphere E) x) (h : ∀ t, dist (p t) (q t) < 2) :
    GenLoop.Homotopic p q :=
  homotopicRel_of_dist_lt_two p.1 q.1 h (Cube.boundary N) fun t ht =>
    (p.2 t ht).trans (q.2 t ht).symm

section Normalize

variable {A : Type*} [TopologicalSpace A]

/-- Pointwise normalization of a nonvanishing map into `E`, as a map into the unit
sphere. -/
private def normalizeMap (g : C(A, E)) (hg : ∀ a, g a ≠ 0) : C(A, UnitSphere E) where
  toFun a := ⟨‖g a‖⁻¹ • g a, mem_sphere_zero_iff_norm.mpr (norm_normalize (hg a))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (((map_continuous g).norm).inv₀ fun a =>
      norm_ne_zero_iff.mpr (hg a)).smul (map_continuous g)

@[simp]
private theorem normalizeMap_coe (g : C(A, E)) (hg : ∀ a, g a ≠ 0) (a : A) :
    (normalizeMap g hg a : E) = ‖g a‖⁻¹ • g a :=
  rfl

/-- If a map into `E` is pointwise within distance `1` of a sphere-valued map, it does
not vanish. -/
private theorem ne_zero_of_dist_lt_one {f : C(A, UnitSphere E)} {g : C(A, E)}
    (h : ∀ a, dist ((f a : E)) (g a) < 1) (a : A) : g a ≠ 0 := by
  intro hc
  have := h a
  rw [hc, dist_zero_right, UnitSphere.norm_coe (f a)] at this
  exact lt_irrefl 1 this

/-- If `g` is pointwise within distance `1` of the sphere-valued `f`, then `f` pairs
positively with `g`. -/
private theorem inner_pos_of_dist_lt_one {f : C(A, UnitSphere E)} {g : C(A, E)}
    (h : ∀ a, dist ((f a : E)) (g a) < 1) (a : A) : 0 < ⟪(f a : E), g a⟫ := by
  have hf : ‖(f a : E)‖ = 1 := UnitSphere.norm_coe (f a)
  have h1 : ⟪(f a : E), (f a : E) - g a⟫ ≤ ‖(f a : E)‖ * ‖(f a : E) - g a‖ :=
    real_inner_le_norm _ _
  have h2 : ‖(f a : E) - g a‖ < 1 := by
    rw [← dist_eq_norm]; exact h a
  have h3 : ⟪(f a : E), (f a : E) - g a⟫
      = ⟪(f a : E), (f a : E)⟫ - ⟪(f a : E), g a⟫ := inner_sub_right _ _ _
  have h4 : ⟪(f a : E), (f a : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hf]; norm_num
  rw [hf, one_mul] at h1
  linarith

/-- A sphere-valued map `f` is homotopic, rel a set `S` on which `g` agrees with `f`,
to the normalization of any map `g` into `E` that stays pointwise within distance `1`
of `f`. -/
private theorem normalizedRawHomotopyRel (f : C(A, UnitSphere E)) (g : C(A, E))
    (h : ∀ a, dist ((f a : E)) (g a) < 1) (S : Set A)
    (hS : ∀ a ∈ S, g a = (f a : E)) :
    f.HomotopicRel (normalizeMap g (ne_zero_of_dist_lt_one h)) S := by
  refine homotopicRel_of_dist_lt_two f _ (fun a => ?_) S (fun a ha => ?_)
  · refine dist_lt_two_of_ne_neg _ _ fun hc => ?_
    have hpos : 0 < ⟪(f a : E), g a⟫ := inner_pos_of_dist_lt_one h a
    have hcoe : (f a : E) = -(‖g a‖⁻¹ • g a) := by
      rw [hc, coe_neg_sphere]; rfl
    have hneg : ⟪(f a : E), g a⟫ = -(‖g a‖⁻¹ * ⟪g a, g a⟫) := by
      rw [hcoe, inner_neg_left, real_inner_smul_left]
    have hg0 : (0 : ℝ) < ‖g a‖ :=
      norm_pos_iff.mpr (ne_zero_of_dist_lt_one h a)
    have hgg : ⟪g a, g a⟫ = ‖g a‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hneg, hgg] at hpos
    have hmul : 0 < ‖g a‖⁻¹ * ‖g a‖ ^ 2 := mul_pos (inv_pos.mpr hg0) (pow_pos hg0 2)
    linarith
  · apply Subtype.ext
    rw [normalizeMap_coe, hS a ha, UnitSphere.norm_coe (f a)]
    simp

end Normalize

end PoincareSphere
end


/-!
# Collaring generalized loops

Every generalized loop `p : Ω^ N X x` is homotopic rel boundary to a "collared"
reparametrization which is constantly equal to the basepoint on the collar
neighborhood of the boundary where some coordinate lies within `1/4` of `{0, 1}`.

The reparametrization applies, in each coordinate, the clamp
`t ↦ projIcc 0 1 (2 * t - 1/2)`, which squashes `[0, 1/4]` to `0` and `[3/4, 1]` to `1`.

Main declarations:

* `PoincareSphere.collared p`: the collared loop;
* `PoincareSphere.collared_eq_basepoint`: `collared p` equals `x` on the collar;
* `PoincareSphere.collarHomotopy`, `PoincareSphere.homotopic_collared`: the straight-line
  reparametrization homotopy `p ≃ collared p` rel `Cube.boundary N`.
-/

noncomputable section

open scoped Topology unitInterval
open Topology.Homotopy Set

namespace PoincareSphere

/-- Clamping a nonpositive real to `[0, 1]` gives `0`. -/
private theorem projIcc_eq_zero {r : ℝ} (hr : r ≤ 0) :
    Set.projIcc (0 : ℝ) 1 zero_le_one r = 0 := by
  apply Subtype.ext
  rw [Set.coe_projIcc, Set.Icc.coe_zero, min_eq_right (hr.trans zero_le_one),
    max_eq_left hr]

/-- Clamping a real that is at least `1` to `[0, 1]` gives `1`. -/
private theorem projIcc_eq_one {r : ℝ} (hr : 1 ≤ r) :
    Set.projIcc (0 : ℝ) 1 zero_le_one r = 1 := by
  apply Subtype.ext
  rw [Set.coe_projIcc, Set.Icc.coe_one, min_eq_left hr, max_eq_right zero_le_one]

variable {N X : Type*} [TopologicalSpace X] {x : X}

/-- The coordinatewise collar reparametrization of the cube: each coordinate `r` is
sent to the clamp of `2 * r - 1/2` to `[0, 1]`. -/
private def collarMap (t : I^N) : I^N := fun i =>
  Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t i : ℝ) - 1 / 2)

private theorem continuous_collarMap : Continuous (collarMap (N := N)) :=
  continuous_pi fun _ => continuous_projIcc.comp <| by fun_prop

private theorem collarMap_mem_boundary {t : I^N} (ht : t ∈ Cube.boundary N) :
    collarMap t ∈ Cube.boundary N := by
  obtain ⟨i, hi | hi⟩ := ht
  · have h0 : (t i : ℝ) = 0 := by rw [hi, Set.Icc.coe_zero]
    exact ⟨i, Or.inl (by simp only [collarMap, h0]; exact projIcc_eq_zero (by norm_num))⟩
  · have h1 : (t i : ℝ) = 1 := by rw [hi, Set.Icc.coe_one]
    exact ⟨i, Or.inr (by simp only [collarMap, h1]; exact projIcc_eq_one (by norm_num))⟩

/-- The collared reparametrization of a generalized loop: constant equal to the
basepoint whenever some coordinate is within `1/4` of the boundary of `I`. -/
private def collared (p : Ω^ N X x) : Ω^ N X x :=
  ⟨p.1.comp ⟨collarMap, continuous_collarMap⟩, fun t ht =>
    p.2 (collarMap t) (collarMap_mem_boundary ht)⟩

@[simp]
private theorem collared_apply (p : Ω^ N X x) (t : I^N) : collared p t = p (collarMap t) :=
  rfl

/-- On the collar (some coordinate within `1/4` of `{0, 1}`), the collared loop is
constantly the basepoint. -/
private theorem collared_eq_basepoint (p : Ω^ N X x) {t : I^N}
    (h : ∃ i, (t i : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t i : ℝ)) :
    collared p t = x := by
  obtain ⟨i, hi | hi⟩ := h
  · exact p.2 (collarMap t)
      ⟨i, Or.inl (by simp only [collarMap]; exact projIcc_eq_zero (by linarith))⟩
  · exact p.2 (collarMap t)
      ⟨i, Or.inr (by simp only [collarMap]; exact projIcc_eq_one (by linarith))⟩

/-- The linear interpolation, at time `s`, between the identity of the cube and the
collar clamp, applied coordinatewise. At `s = 0` it is the identity; at `s = 1` it is
`collarMap`. -/
private def collarHomotopyMap (s : I) (t : I^N) : I^N := fun i =>
  Set.projIcc (0 : ℝ) 1 zero_le_one ((1 + (s : ℝ)) * (t i : ℝ) - (s : ℝ) / 2)

private theorem continuous_collarHomotopyMap :
    Continuous fun st : I × (I^N) => collarHomotopyMap st.1 st.2 :=
  continuous_pi fun _ => continuous_projIcc.comp <| by fun_prop

private theorem collarHomotopyMap_zero (t : I^N) : collarHomotopyMap 0 t = t := by
  funext i
  have h : (1 + ((0 : I) : ℝ)) * (t i : ℝ) - ((0 : I) : ℝ) / 2 = (t i : ℝ) := by
    rw [Set.Icc.coe_zero]; ring
  simp only [collarHomotopyMap]
  rw [h]
  exact Set.projIcc_val zero_le_one (t i)

private theorem collarHomotopyMap_one (t : I^N) : collarHomotopyMap 1 t = collarMap t := by
  funext i
  have h : (1 + ((1 : I) : ℝ)) * (t i : ℝ) - ((1 : I) : ℝ) / 2
      = 2 * (t i : ℝ) - 1 / 2 := by
    rw [Set.Icc.coe_one]; ring
  simp only [collarHomotopyMap, collarMap]
  rw [h]

private theorem collarHomotopyMap_mem_boundary (s : I) {t : I^N} (ht : t ∈ Cube.boundary N) :
    collarHomotopyMap s t ∈ Cube.boundary N := by
  obtain ⟨i, hi | hi⟩ := ht
  · have h0 : (t i : ℝ) = 0 := by rw [hi, Set.Icc.coe_zero]
    refine ⟨i, Or.inl ?_⟩
    simp only [collarHomotopyMap, h0]
    exact projIcc_eq_zero (by have := s.2.1; linarith)
  · have h1 : (t i : ℝ) = 1 := by rw [hi, Set.Icc.coe_one]
    refine ⟨i, Or.inr ?_⟩
    simp only [collarHomotopyMap, h1]
    exact projIcc_eq_one (by have := s.2.1; linarith)

/-- The straight-line reparametrization homotopy from `p` to `collared p`,
rel the cube boundary. -/
private def collarHomotopy (p : Ω^ N X x) :
    ContinuousMap.HomotopyRel p.1 (collared p).1 (Cube.boundary N) where
  toFun st := p (collarHomotopyMap st.1 st.2)
  continuous_toFun := (map_continuous p.1).comp continuous_collarHomotopyMap
  map_zero_left t := by
    show p (collarHomotopyMap 0 t) = p.1 t
    rw [collarHomotopyMap_zero]
    rfl
  map_one_left t := by
    show p (collarHomotopyMap 1 t) = (collared p).1 t
    rw [collarHomotopyMap_one]
    rfl
  prop' s t ht := by
    show p (collarHomotopyMap s t) = p.1 t
    exact (p.2 _ (collarHomotopyMap_mem_boundary s ht)).trans (p.2 t ht).symm

/-- Every generalized loop is homotopic rel boundary to its collared version. -/
private theorem homotopic_collared (p : Ω^ N X x) : GenLoop.Homotopic p (collared p) :=
  ⟨collarHomotopy p⟩

end PoincareSphere
end


/-!
# Smooth approximation of generalized loops in the unit sphere

Every generalized loop `p : Ω^ N (UnitSphere E) x` is homotopic rel boundary to the
pointwise normalization of a `C^∞` map `raw : (N → ℝ) → E` which is exactly the
basepoint near the (clamped) boundary.

The construction: extend the collared loop `PoincareSphere.collared p` to all of `ℝ^N`
by clamping coordinates to the cube (`cubeClamp`); the extension `extended p` is
constant (equal to the basepoint) on the open set `ambientCollar N`, hence `C^∞`
there; Mathlib's `Continuous.exists_contDiff_approx_and_eqOn` produces a globally
`C^∞` map `raw` that is `1/8`-close to `extended p` and agrees with it on the closed
set `closedAmbientCollar N`.  Since `extended p` takes values in the unit sphere,
`raw` never vanishes, and its normalization is a generalized loop homotopic to `p`
via `PoincareSphere.normalizedRawHomotopyRel`.

Main declarations:

* `PoincareSphere.cubeClamp`, `PoincareSphere.extended`;
* `PoincareSphere.ambientCollar`, `PoincareSphere.closedAmbientCollar`;
* `PoincareSphere.Approximation`: the bundled data of a smooth approximation;
* `PoincareSphere.exists_approximation`;
* `PoincareSphere.exists_approximation_of_homotopy_class`.
-/

noncomputable section

open scoped Topology unitInterval ContDiff
open Topology.Homotopy Set Function Metric

namespace PoincareSphere

variable {N : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : UnitSphere E}

/-! ### Clamping `ℝ^N` onto the cube -/

/-- Coordinatewise clamp of `ℝ^N` onto the unit cube. -/
private def cubeClamp (v : N → ℝ) : I^N := fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (v i)

private theorem continuous_cubeClamp : Continuous (cubeClamp (N := N)) :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

@[simp]
private theorem cubeClamp_coords (t : I^N) : cubeClamp (fun i => (t i : ℝ)) = t :=
  funext fun i => Set.projIcc_val zero_le_one (t i)

private theorem cubeClamp_coe_le {v : N → ℝ} {i : N} (h : v i ≤ 1 / 4) :
    ((cubeClamp v i : ℝ)) ≤ 1 / 4 := by
  rw [cubeClamp, Set.coe_projIcc]
  exact max_le (by norm_num) ((min_le_right _ _).trans h)

private theorem le_cubeClamp_coe {v : N → ℝ} {i : N} (h : 3 / 4 ≤ v i) :
    (3 / 4 : ℝ) ≤ (cubeClamp v i : ℝ) := by
  rw [cubeClamp, Set.coe_projIcc]
  exact le_trans (le_min (by norm_num) h) (le_max_right _ _)

/-! ### The ambient collar sets -/

/-- The open collar of the boundary of the cube inside `ℝ^N`: some coordinate is
strictly below `1/4` or strictly above `3/4`. -/
private def ambientCollar (N : Type*) : Set (N → ℝ) :=
  {v | ∃ i, v i < 1 / 4 ∨ 3 / 4 < v i}

/-- A closed set contained in `ambientCollar` and still containing (the coordinates
of) the boundary of the cube: some coordinate is at most `1/5` or at least `4/5`. -/
private def closedAmbientCollar (N : Type*) : Set (N → ℝ) :=
  {v | ∃ i, v i ≤ 1 / 5 ∨ 4 / 5 ≤ v i}

private theorem isOpen_ambientCollar : IsOpen (ambientCollar N) := by
  have h : ambientCollar N
      = ⋃ i, ({v : N → ℝ | v i < 1 / 4} ∪ {v : N → ℝ | 3 / 4 < v i}) := by
    ext v
    simp only [ambientCollar, mem_setOf_eq, mem_iUnion, mem_union]
  rw [h]
  exact isOpen_iUnion fun i =>
    (isOpen_lt (continuous_apply i) continuous_const).union
      (isOpen_lt continuous_const (continuous_apply i))

private theorem isClosed_closedAmbientCollar [Finite N] : IsClosed (closedAmbientCollar N) := by
  have h : closedAmbientCollar N
      = ⋃ i, ({v : N → ℝ | v i ≤ 1 / 5} ∪ {v : N → ℝ | 4 / 5 ≤ v i}) := by
    ext v
    simp only [closedAmbientCollar, mem_setOf_eq, mem_iUnion, mem_union]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_le (continuous_apply i) continuous_const).union
      (isClosed_le continuous_const (continuous_apply i))

private theorem closedAmbientCollar_subset : closedAmbientCollar N ⊆ ambientCollar N := by
  rintro v ⟨i, hi | hi⟩
  · exact ⟨i, Or.inl (by linarith)⟩
  · exact ⟨i, Or.inr (by linarith)⟩

private theorem coords_mem_closedAmbientCollar {t : I^N} (ht : t ∈ Cube.boundary N) :
    (fun i => (t i : ℝ)) ∈ closedAmbientCollar N := by
  obtain ⟨i, hi | hi⟩ := ht
  · refine ⟨i, Or.inl ?_⟩
    show (t i : ℝ) ≤ 1 / 5
    rw [hi, Set.Icc.coe_zero]
    norm_num
  · refine ⟨i, Or.inr ?_⟩
    show (4 / 5 : ℝ) ≤ (t i : ℝ)
    rw [hi, Set.Icc.coe_one]
    norm_num

/-! ### The clamped extension of a collared loop -/

/-- The extension of the collared loop `collared p` to all of `ℝ^N`, by clamping the
coordinates onto the cube and passing to the ambient space `E`. -/
private def extended (p : Ω^ N (UnitSphere E) x) : (N → ℝ) → E := fun v =>
  ((collared p).1 (cubeClamp v) : E)

private theorem continuous_extended (p : Ω^ N (UnitSphere E) x) : Continuous (extended p) :=
  continuous_subtype_val.comp ((map_continuous (collared p).1).comp continuous_cubeClamp)

private theorem norm_extended (p : Ω^ N (UnitSphere E) x) (v : N → ℝ) :
    ‖extended p v‖ = 1 :=
  UnitSphere.norm_coe _

private theorem extended_coords (p : Ω^ N (UnitSphere E) x) (t : I^N) :
    extended p (fun i => (t i : ℝ)) = ((collared p).1 t : E) := by
  show ((collared p).1 (cubeClamp fun i => (t i : ℝ)) : E) = _
  rw [cubeClamp_coords]

/-- On the ambient collar, the clamped extension is constantly the basepoint. -/
private theorem extended_eq_basepoint (p : Ω^ N (UnitSphere E) x) {v : N → ℝ}
    (hv : v ∈ ambientCollar N) : extended p v = (x : E) := by
  obtain ⟨i, hi | hi⟩ := hv
  · exact congrArg Subtype.val (collared_eq_basepoint p ⟨i, Or.inl (cubeClamp_coe_le hi.le)⟩)
  · exact congrArg Subtype.val (collared_eq_basepoint p ⟨i, Or.inr (le_cubeClamp_coe hi.le)⟩)

/-- The clamped extension is `C^∞` (being locally constant) on the open ambient
collar. -/
private theorem contDiffOn_extended [Fintype N] (p : Ω^ N (UnitSphere E) x) :
    ContDiffOn ℝ ∞ (extended p) (ambientCollar N) :=
  contDiffOn_const.congr fun _ hv => extended_eq_basepoint p hv

/-! ### The approximation structure -/

/-- A smooth approximation of a generalized loop `p` in the unit sphere: a `C^∞` map
`raw : ℝ^N → E`, `1/8`-close to the clamped extension of the collared loop, exactly
equal to the basepoint on the closed ambient collar, together with the induced
representative (its pointwise normalization) and the homotopy `p ≃ representative`
rel the cube boundary. -/
private structure Approximation [Fintype N] (p : Ω^ N (UnitSphere E) x) where
  /-- The smooth raw map `ℝ^N → E`. -/
  raw : (N → ℝ) → E
  contDiff_raw : ContDiff ℝ ∞ raw
  raw_close : ∀ v, dist (raw v) (extended p v) < 1 / 8
  raw_eq_basepoint_on_collar : ∀ v ∈ closedAmbientCollar N, raw v = (x : E)
  /-- The normalized representative, a generalized loop homotopic to `p`. -/
  representative : Ω^ N (UnitSphere E) x
  representative_coe : ∀ t : I^N,
    (representative t : E) = ‖raw (fun i => (t i : ℝ))‖⁻¹ • raw (fun i => (t i : ℝ))
  homotopic : GenLoop.Homotopic p representative

/-- The raw map of an approximation never vanishes: it is `1/8`-close to a
sphere-valued map. -/
private theorem Approximation.raw_ne_zero [Fintype N] {p : Ω^ N (UnitSphere E) x} (a : Approximation p)
    (v : N → ℝ) : a.raw v ≠ 0 := by
  intro h0
  have h := a.raw_close v
  rw [h0, dist_zero_left, norm_extended] at h
  norm_num at h

/-- Existence of smooth approximations, via Mathlib's smooth approximation theorem
`Continuous.exists_contDiff_approx_and_eqOn`. -/
private theorem exists_approximation [Fintype N] (p : Ω^ N (UnitSphere E) x) :
    Nonempty (Approximation p) := by
  obtain ⟨g, g_smooth, g_close, g_eq, -⟩ :=
    (continuous_extended p).exists_contDiff_approx_and_eqOn (ε := fun _ => 1 / 8) ⊤
      continuous_const (fun _ => by norm_num)
      isClosed_closedAmbientCollar
      (isOpen_ambientCollar.mem_nhdsSet.mpr closedAmbientCollar_subset)
      (contDiffOn_extended p)
  -- restriction of `g` to the cube
  let gI : C(I^N, E) :=
    ⟨fun t => g (fun i => (t i : ℝ)),
      g_smooth.continuous.comp
        (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))⟩
  have hclose1 : ∀ t : I^N, dist (((collared p).1 t : E)) (gI t) < 1 := by
    intro t
    have h8 := g_close (fun i => (t i : ℝ))
    rw [extended_coords] at h8
    have hsymm : dist (((collared p).1 t : E)) (gI t)
        = dist (gI t) (((collared p).1 t : E)) := dist_comm _ _
    rw [hsymm]
    calc dist (gI t) (((collared p).1 t : E)) < 1 / 8 := h8
    _ < 1 := by norm_num
  have hbnd : ∀ t ∈ Cube.boundary N, gI t = (x : E) := by
    intro t ht
    have h1 : gI t = extended p (fun i => (t i : ℝ)) :=
      g_eq (coords_mem_closedAmbientCollar ht)
    rw [h1, extended_coords]
    exact congrArg Subtype.val ((collared p).2 t ht)
  -- the normalized representative
  refine ⟨⟨g, g_smooth, fun v => by simpa using g_close v,
    fun v hv => (g_eq hv).trans
      (extended_eq_basepoint p (closedAmbientCollar_subset hv)),
    ⟨normalizeMap gI (ne_zero_of_dist_lt_one hclose1), fun t ht => ?_⟩,
    fun t => rfl, ?_⟩⟩
  · apply Subtype.ext
    rw [normalizeMap_coe, hbnd t ht, UnitSphere.norm_coe x, inv_one, one_smul]
  · refine (homotopic_collared p).trans ?_
    exact normalizedRawHomotopyRel (collared p).1 gI hclose1 (Cube.boundary N)
      fun t ht => by
        rw [hbnd t ht]
        exact (congrArg Subtype.val ((collared p).2 t ht)).symm

/-- Every homotopy class in the sphere is represented by the normalization of a
smooth raw map. -/
private theorem exists_approximation_of_homotopy_class [Fintype N]
    (z : HomotopyGroup N (UnitSphere E) x) :
    ∃ (p : Ω^ N (UnitSphere E) x) (a : Approximation p), z = ⟦a.representative⟧ := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep z
  obtain ⟨a⟩ := exists_approximation p
  exact ⟨p, a, Quotient.sound a.homotopic⟩

end PoincareSphere
end


/-!
# Loops missing a point of the sphere are nullhomotopic

A generalized loop in the unit sphere that misses some point `y` is homotopic rel
boundary to the constant loop: transport the loop through the stereographic
projection centred at `y` (whose source is exactly the complement of `y` and whose
target is the whole orthogonal complement), contract the affine straight line
towards the image of the basepoint, and map back.

Main declarations:

* `PoincareSphere.missHomotopy`: the based contraction, as a `HomotopyRel`;
* `PoincareSphere.homotopic_const_of_misses`;
* `PoincareSphere.homotopy_class_eq_one_of_misses` (group version).
-/

noncomputable section

open scoped Topology unitInterval
open Topology.Homotopy Metric

namespace PoincareSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : Type*} {x : UnitSphere E}

/-- A point of the sphere distinct from `y` lies in the source of the stereographic
projection centred at `y`. -/
private theorem mem_stereographic_source {y z : UnitSphere E} (h : z ≠ y) :
    z ∈ (stereographic (UnitSphere.norm_coe y)).source := by
  rw [stereographic_source, Set.mem_compl_singleton_iff]
  exact fun hz => h (hz.trans (Subtype.ext rfl))

/-- The based contraction of a generalized loop missing the point `y`: inside the
stereographic chart centred at `y`, slide along the straight line to the image of
the basepoint. -/
private def missHomotopy (p : Ω^ N (UnitSphere E) x) (y : UnitSphere E)
    (h : ∀ t, p t ≠ y) (hxy : x ≠ y) :
    ContinuousMap.HomotopyRel p.1 (GenLoop.const : Ω^ N (UnitSphere E) x).1
      (Cube.boundary N) where
  toFun st :=
    (stereographic (UnitSphere.norm_coe y)).symm
      ((1 - (st.1 : ℝ)) • stereographic (UnitSphere.norm_coe y) (p.1 st.2)
        + (st.1 : ℝ) • stereographic (UnitSphere.norm_coe y) x)
  continuous_toFun := by
    have hsymm : Continuous (stereographic (UnitSphere.norm_coe y)).symm := by
      have hc := (stereographic (UnitSphere.norm_coe y)).continuousOn_symm
      rw [stereographic_target] at hc
      exact continuousOn_univ.mp hc
    have hA : Continuous fun t : I^N =>
        stereographic (UnitSphere.norm_coe y) (p.1 t) := by
      refine ContinuousOn.comp_continuous
        (stereographic (UnitSphere.norm_coe y)).continuousOn
        (map_continuous p.1) fun t => ?_
      exact mem_stereographic_source (h t)
    have hs : Continuous fun st : I × (I^N) => (st.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact hsymm.comp
      (((continuous_const.sub hs).smul (hA.comp continuous_snd)).add
        (hs.smul continuous_const))
  map_zero_left t := by
    show (stereographic (UnitSphere.norm_coe y)).symm _ = p.1 t
    have hcoef : (1 - ((0 : I) : ℝ)) = 1 := by
      rw [Set.Icc.coe_zero]; ring
    rw [hcoef, one_smul, Set.Icc.coe_zero, zero_smul, add_zero]
    exact (stereographic (UnitSphere.norm_coe y)).left_inv
      (mem_stereographic_source (h t))
  map_one_left t := by
    show (stereographic (UnitSphere.norm_coe y)).symm _ = x
    have hcoef : (1 - ((1 : I) : ℝ)) = 0 := by
      rw [Set.Icc.coe_one]; ring
    rw [hcoef, zero_smul, zero_add, Set.Icc.coe_one, one_smul]
    exact (stereographic (UnitSphere.norm_coe y)).left_inv
      (mem_stereographic_source hxy)
  prop' s t ht := by
    show (stereographic (UnitSphere.norm_coe y)).symm _ = p.1 t
    have hpt : p.1 t = x := p.2 t ht
    rw [hpt, ← add_smul, sub_add_cancel, one_smul]
    exact (stereographic (UnitSphere.norm_coe y)).left_inv
      (mem_stereographic_source hxy)

/-- A generalized loop in the unit sphere missing some point is homotopic rel
boundary to the constant loop. -/
private theorem homotopic_const_of_misses [Nonempty N] (p : Ω^ N (UnitSphere E) x)
    (y : UnitSphere E) (h : ∀ t, p t ≠ y) : GenLoop.Homotopic p GenLoop.const := by
  have hxy : x ≠ y := by
    have hb : (fun _ => 0 : I^N) ∈ Cube.boundary N :=
      ⟨Classical.arbitrary N, Or.inl rfl⟩
    have hpx : p.1 (fun _ => 0) = x := p.2 _ hb
    rw [← hpx]
    exact h _
  exact ⟨missHomotopy p y h hxy⟩

/-- Quotient version: the class of a generalized loop missing a point is the class
of the constant loop. -/
private theorem homotopy_class_eq_const_of_misses [Nonempty N] (p : Ω^ N (UnitSphere E) x)
    (y : UnitSphere E) (h : ∀ t, p t ≠ y) :
    (⟦p⟧ : HomotopyGroup N (UnitSphere E) x) = ⟦GenLoop.const⟧ :=
  Quotient.sound (homotopic_const_of_misses p y h)

/-- Group version: the class of a generalized loop missing a point is the identity
element of the homotopy group. -/
private theorem homotopy_class_eq_one_of_misses [DecidableEq N] [Nonempty N]
    (p : Ω^ N (UnitSphere E) x) (y : UnitSphere E) (h : ∀ t, p t ≠ y) :
    ⟦p⟧ = (1 : HomotopyGroup N (UnitSphere E) x) := by
  rw [HomotopyGroup.one_def]
  exact homotopy_class_eq_const_of_misses p y h

end PoincareSphere
end


/-!
# Low homotopy groups of spheres are trivial

`π_k(Sⁿ) = 0` for `k < n`, and `Sⁿ` is simply connected for `n ≥ 2`.

Proof for `1 ≤ k < n`: represent a class by the normalization of a smooth raw map
`raw : ℝᵏ → ℝⁿ⁺¹` (`PoincareSphere.exists_approximation_of_homotopy_class`).  The cone
`(v, s) ↦ s • raw v` is a `C¹` map from a `(k+1)`-dimensional space to the
`(n+1)`-dimensional space, so by Sard-type dimension counting
(`ContDiff.dense_compl_range_of_finrank_lt_finrank`) its range has dense complement.
A point `w` outside the range and close to the basepoint normalizes to a sphere point
`y` missed by the representative, which is therefore nullhomotopic
(`PoincareSphere.homotopic_const_of_misses`).  For `k = 0` the statement is
path-connectedness of the sphere (`isPathConnected_sphere`).

Main declarations:

* `PoincareSphere.homotopy_class_eq_const_of_succ_lt`: every class in
  `π_{m+1}(Sⁿ)`, `m + 1 < n`, is the constant class;
* `PoincareSphere.homotopyGroup_sphere_subsingleton`: `π_k(Sⁿ)` is trivial for `k < n`;
* `PoincareSphere.sphere_simplyConnected_proof`: `Sⁿ` is simply connected for `2 ≤ n`.
-/

noncomputable section

open scoped Topology unitInterval ContDiff
open Topology.Homotopy Metric Module

namespace PoincareSphere

/-- Every homotopy class in `π_{m+1}` of the `n`-sphere, with `m + 1 < n`, is the
class of the constant loop. -/
private theorem homotopy_class_eq_const_of_succ_lt {m n : ℕ} (h : m + 1 < n)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1))))
    (z : HomotopyGroup (Fin (m + 1)) (UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) x) :
    z = ⟦GenLoop.const⟧ := by
  obtain ⟨p, a, hz⟩ := exists_approximation_of_homotopy_class z
  subst hz
  -- the cone over the raw map
  have hc1 : ContDiff ℝ 1 fun q : (Fin (m + 1) → ℝ) × ℝ => q.2 • a.raw q.1 := by
    have hraw : ContDiff ℝ 1 a.raw := a.contDiff_raw.of_le (by exact_mod_cast le_top)
    exact contDiff_snd.smul (hraw.comp contDiff_fst)
  have hdim : finrank ℝ ((Fin (m + 1) → ℝ) × ℝ)
      < finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
      finrank_euclideanSpace_fin]
    omega
  have hdense : Dense (Set.range fun q : (Fin (m + 1) → ℝ) × ℝ => q.2 • a.raw q.1)ᶜ :=
    hc1.dense_compl_range_of_finrank_lt_finrank hdim
  -- a point outside the cone's range, close to the basepoint
  obtain ⟨w, hwc, hwball⟩ := hdense.exists_mem_open isOpen_ball
    ⟨(x : EuclideanSpace ℝ (Fin (n + 1))), mem_ball_self one_pos⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, mem_ball, dist_zero_left, UnitSphere.norm_coe x] at hwball
    exact lt_irrefl 1 hwball
  have hymem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_normalize hw0)
  -- the representative misses the normalization of `w`
  have hmiss : ∀ t, a.representative t
      ≠ (⟨‖w‖⁻¹ • w, hymem⟩ : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro t hty
    have hcoe : (a.representative t : EuclideanSpace ℝ (Fin (n + 1))) = ‖w‖⁻¹ • w :=
      congrArg Subtype.val hty
    rw [a.representative_coe t] at hcoe
    apply hwc
    refine ⟨((fun i => (t i : ℝ)), ‖w‖ * ‖a.raw (fun i => (t i : ℝ))‖⁻¹), ?_⟩
    show (‖w‖ * ‖a.raw (fun i => (t i : ℝ))‖⁻¹) • a.raw (fun i => (t i : ℝ)) = w
    rw [mul_smul, hcoe, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0),
      one_smul]
  exact homotopy_class_eq_const_of_misses a.representative _ hmiss

/-- **Triviality of low homotopy groups of spheres**: `π_k(Sⁿ)` is a subsingleton
for `k < n`. -/
private theorem homotopyGroup_sphere_subsingleton (k n : ℕ) (h : k < n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Subsingleton
      (HomotopyGroup.Pi k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  cases k with
  | zero =>
    haveI hpc : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
    haveI hzs : Subsingleton
        (ZerothHomotopy (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
      constructor
      intro a b
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b => exact Quotient.sound (hpc.joined a b)
    exact (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).subsingleton
  | succ m =>
    constructor
    intro z z'
    rw [homotopy_class_eq_const_of_succ_lt h x z,
      homotopy_class_eq_const_of_succ_lt h x z']

/-- **Spheres of dimension at least `2` are simply connected.** -/
private theorem sphere_simplyConnected_proof (n : ℕ) (h : 2 ≤ n) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  haveI hpc : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ => ?_⟩
  -- transport the loop to a generalized loop indexed by `Fin 1`
  let q : Ω^ (Fin 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x :=
    ⟨⟨fun c => γ (c 0), by fun_prop⟩, by
      rintro c ⟨i, hi | hi⟩
      · rw [Fin.eq_zero i] at hi
        exact (congrArg γ hi).trans γ.source
      · rw [Fin.eq_zero i] at hi
        exact (congrArg γ hi).trans γ.target⟩
  have hsub : Subsingleton
      (HomotopyGroup.Pi 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) :=
    homotopyGroup_sphere_subsingleton 1 n (by omega) x
  have hq : (⟦q⟧ : HomotopyGroup (Fin 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) = ⟦GenLoop.const⟧ :=
    hsub.elim _ _
  obtain ⟨H⟩ := Quotient.exact hq
  exact
    ⟨{  toFun := fun su => H (su.1, fun _ => su.2)
        map_zero_left := fun u => H.apply_zero _
        map_one_left := fun u => H.apply_one _
        prop' := fun s u hu => H.prop' s (fun _ => u)
          ⟨0, by rcases hu with h0 | h1
                 · exact Or.inl h0
                 · exact Or.inr h1⟩ }⟩

end PoincareSphere
end



private theorem solution (n : ℕ) (hn : 3 ≤ n) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  cases n with
  | zero => omega
  | succ k => exact PoincareSphere.sphere_simplyConnected_proof k (by omega)

#print axioms solution

end

set_option autoImplicit false

open scoped Manifold ContDiff
open SP4Mission

theorem SP4Mission.sphere_simplyConnected (n : ℕ) (hn : 3 ≤ n) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  first
  | exact _root_.solution n hn
  | (apply _root_.solution <;> assumption)
