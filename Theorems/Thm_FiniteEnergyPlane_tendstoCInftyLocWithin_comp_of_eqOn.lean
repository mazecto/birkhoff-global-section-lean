import Definitions.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

section




namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem tendstoCInftyLocWithin_comp_of_eqOn_proof (u : ℕ → ℂ → V 1) (v g : ℂ → V 1) (f : ℂ → ℂ)
    (D N N' : Set ℂ) (hD : UniqueDiffOn ℝ D) (hN : IsClosed N) (hN' : IsClosed N')
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (D \ N)) (hv : ContDiffOn ℝ ∞ v (D \ N))
    (hf : ContDiffOn ℝ ∞ f (D \ N')) (hmap : Set.MapsTo f (D \ N') (D \ N))
    (hg : ∀ z ∈ D \ N', g z = v (f z)) (h : TendstoCInftyLocWithin u v D N) :
    TendstoCInftyLocWithin (fun n z => u n (f z)) g D N' := by
  intro K hK hKc m
  have hDN : UniqueDiffOn ℝ (D \ N) := hD.inter hN.isOpen_compl
  have hDN' : UniqueDiffOn ℝ (D \ N') := hD.inter hN'.isOpen_compl
  have e1 : ∀ (i : ℕ) (F : ℂ → V 1), ∀ x ∈ D \ N,
      iteratedFDerivWithin ℝ i F (D \ N) x = iteratedFDerivWithin ℝ i F D x := fun i F x hx =>
    iteratedFDerivWithin_inter_open hN.isOpen_compl hx.2
  have e2 : ∀ (i : ℕ) (F : ℂ → V 1), ∀ x ∈ D \ N',
      iteratedFDerivWithin ℝ i F (D \ N') x = iteratedFDerivWithin ℝ i F D x := fun i F x hx =>
    iteratedFDerivWithin_inter_open hN'.isOpen_compl hx.2
  have hcont : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i f (D \ N') x‖ ≤ B := fun i =>
    hKc.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hDN').mono hK)
  choose B hB using hcont
  set b : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |B i| with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ ∑ i ∈ Finset.range (m + 1), |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hBb : ∀ i ≤ m, B i ≤ b := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have h3 := le_abs_self (B i)
    change |B i| ≤ _ at this
    linarith
  have hfK : f '' K ⊆ D \ N := by
    rintro _ ⟨x, hx, rfl⟩; exact hmap (hK hx)
  have hfKc : IsCompact (f '' K) := hKc.image_of_continuousOn (hf.continuousOn.mono hK)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set c : ℝ := (m.factorial : ℝ) * b ^ m with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (m + 1), ∀ y ∈ f '' K,
      dist (iteratedFDerivWithin ℝ i v D y) (iteratedFDerivWithin ℝ i (u n) D y) < ε / (2 * c) := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact Metric.tendstoUniformlyOn_iff.1 (h _ hfK hfKc i) _ (by positivity)
  filter_upwards [hev] with n hn x hx
  have hxD := hK hx
  have hle : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hvf : ContDiffOn ℝ ∞ (fun z => v (f z)) (D \ N') := hv.comp hf hmap
  have huf : ContDiffOn ℝ ∞ (fun z => u n (f z)) (D \ N') := (hu n).comp hf hmap
  have hsub : ∀ {s : Set ℂ} (_ : UniqueDiffOn ℝ s) (F G : ℂ → V 1) (_ : ContDiffOn ℝ ∞ F s)
      (_ : ContDiffOn ℝ ∞ G s) (i : ℕ) (y : ℂ) (_ : y ∈ s),
      iteratedFDerivWithin ℝ i (F - G) s y =
        iteratedFDerivWithin ℝ i F s y - iteratedFDerivWithin ℝ i G s y := by
    intro s hs F G hF hG i y hy
    exact iteratedFDerivWithin_sub_apply ((hF y hy).of_le (by exact_mod_cast le_top))
      ((hG y hy).of_le (by exact_mod_cast le_top)) hs hy
  have hgx : iteratedFDerivWithin ℝ m g D x =
      iteratedFDerivWithin ℝ m (fun z => v (f z)) (D \ N') x := by
    rw [← e2 m g x hxD]; exact iteratedFDerivWithin_congr hg hxD m
  rw [hgx, ← e2 m (fun z => u n (f z)) x hxD, dist_eq_norm, ← hsub hDN' _ _ hvf huf m x hxD]
  have key := norm_iteratedFDerivWithin_comp_le (g := v - u n) (f := f) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (hv.sub (hu n)) hf hle hDN hDN' hmap hxD (C := ε / (2 * c)) (D := b)
    (by
      intro i hi
      have hy : f x ∈ f '' K := ⟨x, hx, rfl⟩
      rw [hsub hDN _ _ hv (hu n) i _ (hfK hy), e1 i _ _ (hfK hy), e1 i _ _ (hfK hy), ← dist_eq_norm]
      exact (hn i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) _ hy).le)
    (by
      intro i h1 hi
      exact (hB i x hx).trans ((hBb i hi).trans (le_self_pow₀ hb1 (by omega))))
  have hfin : (m.factorial : ℝ) * (ε / (2 * c)) * b ^ m = ε / 2 := by
    rw [show (m.factorial : ℝ) * (ε / (2 * c)) * b ^ m = c * (ε / (2 * c)) by rw [hc]; ring]
    field_simp
  rw [hfin] at key
  exact lt_of_le_of_lt key (by linarith)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

private theorem solution (u : ℕ → ℂ → V 1) (v g : ℂ → V 1) (f : ℂ → ℂ)
    (D N N' : Set ℂ) (hD : UniqueDiffOn ℝ D) (hN : IsClosed N) (hN' : IsClosed N')
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (D \ N)) (hv : ContDiffOn ℝ ∞ v (D \ N))
    (hf : ContDiffOn ℝ ∞ f (D \ N')) (hmap : Set.MapsTo f (D \ N') (D \ N))
    (hg : ∀ z ∈ D \ N', g z = v (f z)) (h : TendstoCInftyLocWithin u v D N) :
    TendstoCInftyLocWithin (fun n z => u n (f z)) g D N' :=
  tendstoCInftyLocWithin_comp_of_eqOn_proof u v g f D N N' hD hN hN' hu hv hf hmap hg h

end

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `C^∞_loc` convergence up to the boundary is preserved under a smooth change of variables. Let `D ⊆ ℂ` be a set
of unique differentiability and `N`, `N'` closed. Let `u n` and `v` be smooth on `D \ N`, with `u n → v` in
`C^∞_loc` on `D \ N` (derivatives within `D`), and let `f` be smooth on `D \ N'` with values in `D \ N`. If
`g = v ∘ f` on `D \ N'`, then `u n ∘ f → g` in `C^∞_loc` on `D \ N'`. -/
theorem tendstoCInftyLocWithin_comp_of_eqOn (u : ℕ → ℂ → V 1) (v g : ℂ → V 1) (f : ℂ → ℂ)
    (D N N' : Set ℂ) (hD : UniqueDiffOn ℝ D) (hN : IsClosed N) (hN' : IsClosed N')
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (D \ N)) (hv : ContDiffOn ℝ ∞ v (D \ N))
    (hf : ContDiffOn ℝ ∞ f (D \ N')) (hmap : Set.MapsTo f (D \ N') (D \ N))
    (hg : ∀ z ∈ D \ N', g z = v (f z)) (h : TendstoCInftyLocWithin u v D N) :
    TendstoCInftyLocWithin (fun n z => u n (f z)) g D N' := by
  first
  | exact _root_.solution u v g f D N N' hD hN hN' hu hv hf hmap hg h
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
