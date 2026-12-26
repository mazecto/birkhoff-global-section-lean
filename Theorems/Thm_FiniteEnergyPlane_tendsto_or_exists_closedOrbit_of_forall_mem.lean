import Mathlib
import Theorems.Thm_TeschlODE_Planar_generalized_poincare_bendixson

section




namespace FiniteEnergyPlane

open Metric Set Filter Topology TeschlODE.Planar
open scoped ContDiff NNReal

/-- cluster points of a curve in a compact set form a connected set -/
private lemma ssd_cluster_conn {l : Filter ℝ} [NeBot l]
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

private lemma ssd_atTop_conn : ∀ s ∈ (atTop : Filter ℝ), ∃ t ∈ (atTop : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.1 hs
  exact ⟨Ici a, Ici_mem_atTop a, ha, isPreconnected_Ici⟩

private lemma ssd_atBot_conn : ∀ s ∈ (atBot : Filter ℝ), ∃ t ∈ (atBot : Filter ℝ), t ⊆ s ∧ IsPreconnected t := by
  intro s hs
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hs
  exact ⟨Iic a, Iic_mem_atBot a, ha, isPreconnected_Iic⟩

/-- coordinates on the plane -/
private noncomputable def ssdι : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL

private lemma ssdι_zero (z : ℂ) : ssdι z 0 = z.re := by simp [ssdι]
private lemma ssdι_one (z : ℂ) : ssdι z 1 = z.im := by simp [ssdι]

/-- the field in coordinates -/
private noncomputable def ssdf (X : ℂ → ℂ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun v => ssdι (X (ssdι.symm v))

private lemma ssd_deriv (X : ℂ → ℂ) (Φ : ℝ → ℂ → ℂ)
    (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (s : ℝ) :
    HasDerivAt (fun s => ssdι (Φ s x)) (ssdf X (ssdι (Φ s x))) s := by
  have h := ssdι.hasFDerivAt.comp_hasDerivAt s (hΦd s x)
  have e : ssdf X (ssdι (Φ s x)) = ssdι (X (Φ s x)) := by simp [ssdf]
  rw [e]; exact h

private lemma ssd_flow (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (t : ℝ) :
    t ∈ lifetime (ssdf X) univ (ssdι x) ∧ flow (ssdf X) univ t (ssdι x) = ssdι (Φ t x) := by
  have hlt : t ∈ lifetime (ssdf X) univ (ssdι x) :=
    ⟨univ, fun s => ssdι (Φ s x), isOpen_univ, ordConnected_univ, trivial, trivial, by simp [hΦ0],
      fun s _ => ⟨trivial, ssd_deriv X Φ hΦd x s⟩⟩
  refine ⟨hlt, ?_⟩
  obtain ⟨C, hC⟩ := hX.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
  rw [flow, dif_pos hlt]
  obtain ⟨hJ, hJc, h0, ht, hφ0, hφ⟩ := Classical.choose_spec (Classical.choose_spec hlt)
  set J := Classical.choose hlt with hJdef
  set φ := Classical.choose (Classical.choose_spec hlt) with hφdef
  set ψ : ℝ → ℂ := fun s => ssdι.symm (φ s) with hψ
  have hψd : ∀ s ∈ J, HasDerivAt ψ (X (ψ s)) s := by
    intro s hs
    have h := ssdι.symm.hasFDerivAt.comp_hasDerivAt s (hφ s hs).2
    have e : ssdι.symm (ssdf X (φ s)) = X (ψ s) := by simp [ssdf, hψ]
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
  have h4 : ssdι (ψ t) = ssdι (Φ t x) := congrArg _ h3
  simpa [hψ] using h4

private lemma ssd_omega (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) (x : ℂ) (σ : Bool) :
    omegaLimitSet (ssdf X) univ σ (ssdι x) =
      ssdι '' {y | MapClusterPt y (if σ then atTop else atBot) (fun t => Φ t x)} := by
  ext v
  constructor
  · rintro ⟨-, u, -, hu, hv⟩
    refine ⟨ssdι.symm v, ?_, by simp⟩
    have h1 : Tendsto (fun k => Φ (u k) x) atTop (𝓝 (ssdι.symm v)) := by
      have := (ssdι.symm.continuous.tendsto v).comp hv
      refine this.congr fun k => ?_
      simp [(ssd_flow X hX hXK Φ hΦ0 hΦd x (u k)).2]
    exact MapClusterPt.of_comp hu h1.mapClusterPt
  · rintro ⟨y, hy, rfl⟩
    have : IsCountablyGenerated (if σ then (atTop : Filter ℝ) else atBot) := by
      split <;> infer_instance
    obtain ⟨u, hy', hu⟩ := MapClusterPt.exists_seq_tendsto hy
    refine ⟨trivial, u, fun k => (ssd_flow X hX hXK Φ hΦ0 hΦd x (u k)).1, hu, ?_⟩
    refine ((ssdι.continuous.tendsto y).comp hy').congr fun k => ?_
    exact (ssd_flow X hX hXK Φ hΦ0 hΦd x (u k)).2.symm

/-- the limit set of a half-orbit in a compact set with one zero -/
private theorem ssd_limit (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X) (Φ : ℝ → ℂ → ℂ)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (z₀ : ℂ) (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀)
    (x : ℂ) (hx : ∀ t ≥ 0, Φ t x ∈ K) :
    Tendsto (fun t => Φ t x) atTop (𝓝 z₀) ∨
      ∃ y, X y ≠ 0 ∧ (∀ t, Φ t y ∈ K ∧ MapClusterPt (Φ t y) atTop fun s => Φ s x) ∧
        ((∃ T > 0, ∀ t, Φ (t + T) y = Φ t y) ∨
          (Tendsto (fun t => Φ t y) atTop (𝓝 z₀) ∧ Tendsto (fun t => Φ t y) atBot (𝓝 z₀))) := by
  have hgc : ∀ x, Continuous fun t => Φ t x := fun x =>
    continuous_iff_continuousAt.2 fun t => (hΦd t x).continuousAt
  have hev : ∀ᶠ t in atTop, Φ t x ∈ K := (eventually_ge_atTop 0).mono hx
  set S := {y | MapClusterPt y atTop (fun t => Φ t x)} with hS
  have hSK : S ⊆ K := fun y hy => hK.isClosed.mem_of_mapClusterPt hy hev
  have hSne : S.Nonempty := by
    obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun t => Φ t x)
      (by rw [le_principal_iff, mem_map]; exact hev)
    exact ⟨y, hy⟩
  have hSc : IsCompact S := hK.of_isClosed_subset isClosed_setOf_clusterPt hSK
  have hconv : S ⊆ {z₀} → Tendsto (fun t => Φ t x) atTop (𝓝 z₀) := fun h =>
    hK.tendsto_nhds_of_unique_mapClusterPt hev fun y _ hy => h hy
  -- the limit set is that of a curve that stays in `K`
  have hSconn : IsPreconnected S := by
    have h1 := ssd_cluster_conn (l := atTop) ssd_atTop_conn (fun t => Φ (max t 0) x)
      ((hgc x).comp (continuous_id.max continuous_const)) K hK (fun t => hx _ (le_max_right _ _))
    have h2 : (fun t => Φ (max t 0) x) =ᶠ[atTop] fun t => Φ t x :=
      (eventually_ge_atTop 0).mono fun t ht => by simp only [max_eq_left ht]
    have h3 : {y | MapClusterPt y atTop fun t => Φ (max t 0) x} = S := by
      ext y; simp only [hS, mem_setOf_eq, MapClusterPt, Filter.map_congr h2]
    rwa [h3] at h1
  have hom := ssd_omega X hX hXK Φ hΦ0 hΦd
  have hom1 : omegaLimitSet (ssdf X) univ true (ssdι x) = ssdι '' S := by rw [hom]; simp [hS]
  have hpt := generalized_poincare_bendixson (M := univ) isOpen_univ (f := ssdf X)
    ((ssdι.contDiff.comp (hX.comp ssdι.symm.contDiff)).contDiffOn) true (x := ssdι x) trivial
    (by rw [hom1]; exact hSne.image _) (by rw [hom1]; exact hSc.image ssdι.continuous)
    (by rw [hom1]; exact hSconn.image _ ssdι.continuous.continuousOn)
    (by
      refine (finite_singleton (ssdι z₀)).subset ?_
      rintro v ⟨hv, hv0⟩
      rw [hom1] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      have : X y = 0 := by simpa [ssdf] using hv0
      rw [hz₀ y (hSK hy) this]; rfl)
  rw [hom1] at hpt
  have horb : ∀ y, orbit (ssdf X) univ (ssdι y) ⊆ ssdι '' S → ∀ t, Φ t y ∈ S := by
    intro y hy t
    obtain ⟨w, hw, hwe⟩ := hy ⟨t, (ssd_flow X hX hXK Φ hΦ0 hΦd y t).1, (ssd_flow X hX hXK Φ hΦ0 hΦd y t).2⟩
    rwa [← ssdι.injective hwe]
  rcases hpt with ⟨v, hv0, hv⟩ | ⟨v, ⟨T, hT, -, hTv⟩, hv0, hv⟩ | h
  · left
    apply hconv
    intro y hy
    have h1 : ssdι y = v := by
      have : ssdι y ∈ ssdι '' S := ⟨y, hy, rfl⟩
      rw [hv] at this; exact this
    have h2 : X y = 0 := by rw [← h1] at hv0; simpa [ssdf] using hv0
    exact hz₀ y (hSK hy) h2
  · right
    obtain ⟨y, rfl⟩ := ssdι.surjective v
    rw [(ssd_flow X hX hXK Φ hΦ0 hΦd y T).2] at hTv
    have hTy : Φ T y = y := ssdι.injective hTv
    have ho := horb y hv.ge
    refine ⟨y, fun h => hv0 (by simp [ssdf, h]), fun t => ⟨hSK (ho t), ho t⟩, Or.inl ⟨T, hT, ?_⟩⟩
    obtain ⟨C, hC⟩ := hX.lipschitzWith_of_hasCompactSupport hXK one_ne_zero
    refine congrFun (ODE_solution_unique_univ (v := fun _ => X) (K := C) (s := fun _ => univ) (t₀ := 0)
      (fun _ => hC.lipschitzOnWith) (fun s => ⟨?_, trivial⟩) (fun s => ⟨hΦd s _, trivial⟩)
      (by simp [hΦ0, hTy]))
    exact (hΦd (s + T) y).comp_add_const s T
  · by_cases hS0 : S ⊆ {z₀}
    · exact Or.inl (hconv hS0)
    right
    obtain ⟨y, hy, hyz⟩ := not_subset.1 hS0
    have hy0 : X y ≠ 0 := fun h => hyz (hz₀ y (hSK hy) h)
    rcases h (ssdι y) ⟨y, hy, rfl⟩ with h | ⟨ho, -, a, ha, b, hb, ha0, hb0, haω, hbω⟩
    · exact absurd (by simpa [ssdf] using h) hy0
    have ho := horb y ho
    have lim : ∀ c ∈ ssdι '' S, ssdf X c = 0 → ∀ σ : Bool, omegaLimitSet (ssdf X) univ σ (ssdι y) = {c} →
        Tendsto (fun t => Φ t y) (if σ then atTop else atBot) (𝓝 z₀) := by
      rintro _ ⟨c, hc, rfl⟩ hc0 σ hσ
      have hc' : c = z₀ := hz₀ c (hSK hc) (by simpa [ssdf] using hc0)
      rw [hom] at hσ
      refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun t => hSK (ho t)) fun w _ hw => ?_
      have : ssdι w ∈ ({ssdι c} : Set _) := by rw [← hσ]; exact ⟨w, hw, rfl⟩
      rw [← hc']; exact ssdι.injective this
    exact ⟨y, hy0, fun t => ⟨hSK (ho t), ho t⟩, Or.inr
      ⟨by simpa using lim a ha ha0 true haω, by simpa using lim b hb hb0 false hbω⟩⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

private theorem solution (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X)
    (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (z₀ : ℂ) (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀)
    (x : ℂ) (hx : ∀ t ≥ 0, Φ t x ∈ K) :
    Tendsto (fun t => Φ t x) atTop (𝓝 z₀) ∨
      ∃ y, X y ≠ 0 ∧ (∀ t, Φ t y ∈ K ∧ MapClusterPt (Φ t y) atTop fun s => Φ s x) ∧
        ((∃ T > 0, ∀ t, Φ (t + T) y = Φ t y) ∨
          (Tendsto (fun t => Φ t y) atTop (𝓝 z₀) ∧ Tendsto (fun t => Φ t y) atBot (𝓝 z₀))) :=
  ssd_limit X hX hXK Φ hΦ0 hΦd K hK z₀ hz₀ x hx

end

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Limits of a half-orbit in a compact planar set with at most one zero. Let `Φ` be the flow of a compactly supported `C¹` vector
field `X` on the plane, let `K` be a compact set in which `X` has no zero other than `z₀`, and let the forward half-orbit of `x` lie in `K`.
Then it tends to `z₀`, or its limit set contains the whole orbit, in `K`, of a point `y` with `X y ≠ 0` that is periodic or
tends to `z₀` in both time directions. -/
theorem tendsto_or_exists_closedOrbit_of_forall_mem (X : ℂ → ℂ) (hX : ContDiff ℝ 1 X) (hXK : HasCompactSupport X)
    (Φ : ℝ → ℂ → ℂ) (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (K : Set ℂ) (hK : IsCompact K) (z₀ : ℂ) (hz₀ : ∀ x ∈ K, X x = 0 → x = z₀)
    (x : ℂ) (hx : ∀ t ≥ 0, Φ t x ∈ K) :
    Tendsto (fun t => Φ t x) atTop (𝓝 z₀) ∨
      ∃ y, X y ≠ 0 ∧ (∀ t, Φ t y ∈ K ∧ MapClusterPt (Φ t y) atTop fun s => Φ s x) ∧
        ((∃ T > 0, ∀ t, Φ (t + T) y = Φ t y) ∨
          (Tendsto (fun t => Φ t y) atTop (𝓝 z₀) ∧ Tendsto (fun t => Φ t y) atBot (𝓝 z₀))) := by
  first
  | exact _root_.solution X hX hXK Φ hΦ0 hΦd K hK z₀ hz₀ x hx
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
