import Definitions.Def_BirkhoffGlobalSection
import Mathlib

section

open BirkhoffGlobalSection
private theorem solution {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hfree : IsAntipodallyFreeComponent μ c)
    (δ : AntipodalPeriodicTrajectory φ) :
    IsAntipodalDoubleCover φ (antipodalTrajectoryDoubleLift φ hanti δ) := by
  dsimp [IsAntipodalDoubleCover, antipodalTrajectoryDoubleLift, IsSimplePeriodicOrbit]
  constructor
  · intro t ht0 htp
    by_cases hlt : t < δ.period
    · exact fun h => (δ.prime t ht0 hlt).1 (congrArg (fun s : LeftEnergyState μ c => (s : Phase)) h)
    · by_cases heq : t = δ.period
      · rw [heq]
        intro h
        exact (hfree δ.point) (by
          have hval : (φ.toFun δ.period δ.point : Phase) = (δ.point : Phase) :=
            congrArg (fun s : LeftEnergyState μ c => (s : Phase)) h
          have hneg : -(δ.point : Phase) = (δ.point : Phase) := by
            rw [← δ.antipodal_closed]
            exact hval
          simpa using congrArg (fun x : Phase => -x) hneg)
      · have hlt' : δ.period < t := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => heq (h.symm))
        have r0 : 0 < t - δ.period := by linarith
        have rlt : t - δ.period < δ.period := by linarith
        have ht : t = (t - δ.period) + δ.period := by ring
        have hmain : (φ t δ.point : Phase) = -(φ (t - δ.period) δ.point : Phase) := by
          calc
            (φ t δ.point : Phase) = (φ (t - δ.period) (φ δ.period δ.point) : Phase) := by
                  conv_lhs => rw [ht]
                  rw [φ.map_add]
            _ = -(φ (t - δ.period) δ.point : Phase) :=
                  hanti (t - δ.period) δ.point (φ δ.period δ.point) δ.antipodal_closed
        exact fun h => (δ.prime (t - δ.period) r0 rlt).2 (by
          have hval : (φ t δ.point : Phase) = (δ.point : Phase) :=
            congrArg (fun s : LeftEnergyState μ c => (s : Phase)) h
          have hneg : -(φ (t - δ.period) δ.point : Phase) = (δ.point : Phase) := by
            rw [← hmain]
            exact hval
          simpa using congrArg (fun x : Phase => -x) hneg)
  · rw [show (2 * δ.period) / 2 = δ.period by ring]
    exact δ.antipodal_closed

end

namespace BirkhoffGlobalSection

/-- A prime antipodally closed trajectory becomes a least-period closed orbit
after traversing it twice on a free Levi-Civita cover. -/
theorem antipodal_trajectory_double_lift_is_double_cover {μ c : ℝ}
    (φ : Flow ℝ (LeftEnergyState μ c))
    (hanti : IsAntipodallyEquivariantFlow μ c φ)
    (hfree : IsAntipodallyFreeComponent μ c)
    (δ : AntipodalPeriodicTrajectory φ) :
    IsAntipodalDoubleCover φ
      (antipodalTrajectoryDoubleLift φ hanti δ) := by
  first
  | exact _root_.solution φ hanti hfree δ
  | (apply _root_.solution <;> assumption)

end BirkhoffGlobalSection
