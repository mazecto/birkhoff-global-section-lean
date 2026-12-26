import Definitions.Def_FiniteEnergyPlane_Asymptotics
import Mathlib
import Theorems.Thm_FiniteEnergyPlane_exists_reebOrbit_families_finite

section




namespace FiniteEnergyPlane

private theorem npo_countable {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) :
    {A : Set (V n) | ∃ Q : ReebOrbit H, Set.range Q.x = A}.Countable := by
  choose N Q δ _ _ hQ _ using fun k : ℕ =>
    exists_reebOrbit_families_finite H hH (k : ℝ) (fun Q _ => hnd Q)
  refine (Set.countable_iUnion fun k => Set.countable_range fun i => Set.range (Q k i).x).mono ?_
  rintro _ ⟨R, rfl⟩
  obtain ⟨k, hk⟩ := exists_nat_ge R.T
  obtain ⟨i, _, c, hc⟩ := hQ k R hk
  refine Set.mem_iUnion.2 ⟨k, i, ?_⟩
  ext y
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ - c, by rw [hc]; simp⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ + c, (hc τ).symm⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

private theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) :
    {A : Set (V n) | ∃ Q : ReebOrbit H, Set.range Q.x = A}.Countable :=
  npo_countable H hH hnd

end

namespace FiniteEnergyPlane

/-- If every periodic Reeb orbit on a strictly star-shaped level is nondegenerate, then there are at most countably many
images of periodic Reeb orbits. -/
theorem countable_setOf_range_reebOrbit {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (hnd : ∀ Q : ReebOrbit H, Q.IsNondegenerate) :
    {A : Set (V n) | ∃ Q : ReebOrbit H, Set.range Q.x = A}.Countable := by
  first
  | exact _root_.solution H hH hnd
  | (apply _root_.solution <;> assumption)

end FiniteEnergyPlane
