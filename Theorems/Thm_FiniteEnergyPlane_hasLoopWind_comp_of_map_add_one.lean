import Definitions.Def_FiniteEnergyPlane_Winding
import Theorems.Thm_FiniteEnergyPlane_hasLoopWind_of_continuousOn_family

section




namespace FiniteEnergyPlane

private theorem hasLoopWind_comp_of_map_add_one_aux {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) :
    HasLoopWind (fun t => f (ψ t)) k := by
  obtain ⟨hfc, hfp, hf0, -⟩ := id hf
  let F : ℝ → ℝ → ℂ := fun l t => f (t + l * (ψ t - t))
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ) := by
    apply Continuous.continuousOn
    exact hfc.comp (continuous_snd.add (continuous_fst.mul
      ((hψ.comp continuous_snd).sub continuous_snd)))
  have hper : ∀ l ∈ Set.Icc (0 : ℝ) 1, Function.Periodic (F l) 1 := by
    intro l _ t
    simp only [F, hψ1]
    have : t + 1 + l * (ψ t + 1 - (t + 1)) = (t + l * (ψ t - t)) + 1 := by ring
    rw [this, hfp]
  have h0 : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ t, F l t ≠ 0 := fun l _ t => hf0 _
  have hk : HasLoopWind (F 0) k := by
    have : F 0 = f := by funext t; simp [F]
    rw [this]; exact hf
  have := hasLoopWind_of_continuousOn_family F hF hper h0 hk 1 ⟨zero_le_one, le_rfl⟩
  have e : F 1 = fun t => f (ψ t) := by funext t; simp [F]
  rwa [e] at this

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) :
    HasLoopWind (fun t => f (ψ t)) k :=
  hasLoopWind_comp_of_map_add_one_aux hf ψ hψ hψ1

end

namespace FiniteEnergyPlane

/-- The winding number of a loop in `ℂ \ {0}` is unchanged by a degree-one reparametrization:
if `ψ : ℝ → ℝ` is continuous with `ψ (t + 1) = ψ t + 1` for all `t`, then `f ∘ ψ` has the same
winding number as `f`. -/
theorem hasLoopWind_comp_of_map_add_one {f : ℝ → ℂ} {k : ℤ} (hf : HasLoopWind f k) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (hψ1 : ∀ t, ψ (t + 1) = ψ t + 1) :
    HasLoopWind (fun t => f (ψ t)) k := by
  first
  | exact _root_.solution hf ψ hψ hψ1
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
