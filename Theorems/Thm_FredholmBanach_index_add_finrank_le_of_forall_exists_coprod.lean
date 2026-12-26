import Definitions.Def_FredholmBanach_Setting
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Theorems.Thm_FredholmBanach_isOpen_isFredholm_index_locallyConstant
import Theorems.Thm_FredholmBanach_isFredholm_iff_finiteDimensional
import Theorems.Thm_FredholmBanach_index_comp

section




namespace FredholmBanach

open Topology

/-- Enlarging the domain of a Fredholm operator by a finite-dimensional space raises the index. -/
private theorem KFR_index_coprod {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) (hT : T.IsFredholm)
    (P : V →L[ℝ] F) :
    index T + (Module.finrank ℝ V : ℤ) ≤ (Module.finrank ℝ (P.coprod T).ker : ℤ) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨hk, hc⟩ := (isFredholm_iff_finiteDimensional T).1 hT
  set i : E →L[ℝ] V × E := ContinuousLinearMap.inr ℝ V E with hi
  have hik : i.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : i x = 0 := hx
    simpa [hi] using congrArg Prod.snd hx'
  have hir : i.range = (ContinuousLinearMap.fst ℝ V E).ker := by
    ext ⟨v, x⟩
    constructor
    · rintro ⟨y, hy⟩
      have : i y = (v, x) := hy
      show v = 0
      simpa [hi] using (congrArg Prod.fst this).symm
    · intro h
      have h' : v = 0 := h
      exact ⟨x, by subst h'; rfl⟩
  have hfs : Function.Surjective (ContinuousLinearMap.fst ℝ V E : V × E →ₗ[ℝ] V) :=
    fun v => ⟨(v, 0), rfl⟩
  let q : ((V × E) ⧸ i.range) ≃ₗ[ℝ] V :=
    (Submodule.quotEquivOfEq _ _ hir).trans
      ((ContinuousLinearMap.fst ℝ V E : V × E →ₗ[ℝ] V).quotKerEquivOfSurjective hfs)
  have hiF : i.IsFredholm := (isFredholm_iff_finiteDimensional i).2
    ⟨by rw [hik]; infer_instance, q.symm.finiteDimensional⟩
  have hii : index i = -(Module.finrank ℝ V : ℤ) := by
    unfold index
    rw [q.finrank_eq, hik]; simp
  have hcomp : (P.coprod T).comp i = T := by ext x; simp [hi]
  have hr : T.range ≤ (P.coprod T).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(0, x), by simp⟩
  have hUF : (P.coprod T).IsFredholm := by
    refine (isFredholm_iff_finiteDimensional _).2 ⟨?_, ?_⟩
    · let g : (P.coprod T).ker →ₗ[ℝ] V :=
        (ContinuousLinearMap.fst ℝ V E : V × E →ₗ[ℝ] V).comp (P.coprod T).ker.subtype
      let h : g.ker →ₗ[ℝ] T.ker := LinearMap.codRestrict _
        (((ContinuousLinearMap.snd ℝ V E : V × E →ₗ[ℝ] E).comp (P.coprod T).ker.subtype).comp
          g.ker.subtype) (by
          rintro ⟨⟨⟨v, x⟩, hvx⟩, hg⟩
          have hv : v = 0 := hg
          have h0 : P v + T x = 0 := by simpa using hvx
          show T x = 0
          simpa [hv] using h0)
      have hh : Function.Injective h := by
        rintro ⟨⟨⟨v, x⟩, hvx⟩, hg⟩ ⟨⟨⟨v', x'⟩, hvx'⟩, hg'⟩ heq
        have hv : v = 0 := hg
        have hv' : v' = 0 := hg'
        have hx : x = x' := congrArg Subtype.val heq
        subst hv hv' hx; rfl
      refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_⟩
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq]
        have hgk : FiniteDimensional ℝ g.ker := FiniteDimensional.of_injective h hh
        exact Module.Finite.iff_fg.1 hgk
    · exact Module.Finite.of_surjective (Submodule.factor hr)
        (Submodule.factor_surjective hr)
  have h1 := index_comp hiF hUF
  rw [hcomp, hii] at h1
  have h2 : index (P.coprod T) ≤ (Module.finrank ℝ (P.coprod T).ker : ℤ) := by
    unfold index; omega
  omega

/-- The index of a Fredholm operator `T` is at most `n - dim V` if, arbitrarily close to `T`, some
operator `T'` has an extension to `V × E` whose kernel has dimension at most `n`. -/
private theorem index_add_finrank_le_of_forall_exists_coprod_aux {V E F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : T.IsFredholm) (n : ℕ)
    (h : ∀ ε > 0, ∃ (T' : E →L[ℝ] F) (P : V →L[ℝ] F), ‖T' - T‖ < ε ∧
      Module.finrank ℝ (P.coprod T').ker ≤ n) :
    index T + (Module.finrank ℝ V : ℤ) ≤ n := by
  have hfo := isOpen_isFredholm_index_locallyConstant (𝕜 := ℝ) (E := E) (F := F)
  have h1 : ∀ᶠ v in 𝓝 T, v.IsFredholm := hfo.1.mem_nhds hT
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and (hfo.2 T hT))
  obtain ⟨T', P, hd, hk⟩ := h ε hε
  obtain ⟨hF', hi⟩ := hb (show dist T' T < ε by rwa [dist_eq_norm])
  have := KFR_index_coprod T' hF' P
  rw [hi] at this
  have hk' : (Module.finrank ℝ (P.coprod T').ker : ℤ) ≤ n := by exact_mod_cast hk
  omega

end FredholmBanach

open FredholmBanach

private theorem solution {V E F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : T.IsFredholm) (n : ℕ)
    (h : ∀ ε > 0, ∃ (T' : E →L[ℝ] F) (P : V →L[ℝ] F), ‖T' - T‖ < ε ∧
      Module.finrank ℝ (P.coprod T').ker ≤ n) :
    index T + (Module.finrank ℝ V : ℤ) ≤ n :=
  FredholmBanach.index_add_finrank_le_of_forall_exists_coprod_aux T hT n h

end

namespace FredholmBanach

/-- The index of a Fredholm operator `T` is at most `n - dim V` if, arbitrarily close to `T`, some
operator `T'` has an extension to `V × E` whose kernel has dimension at most `n`. -/
theorem index_add_finrank_le_of_forall_exists_coprod {V E F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : T.IsFredholm) (n : ℕ)
    (h : ∀ ε > 0, ∃ (T' : E →L[ℝ] F) (P : V →L[ℝ] F), ‖T' - T‖ < ε ∧
      Module.finrank ℝ (P.coprod T').ker ≤ n) :
    index T + (Module.finrank ℝ V : ℤ) ≤ n := by
  first
  | exact _root_.solution T hT n h
  | (apply _root_.solution <;> assumption)

end FredholmBanach
