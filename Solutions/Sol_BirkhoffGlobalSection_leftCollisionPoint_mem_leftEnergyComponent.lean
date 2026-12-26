import Definitions.Def_BirkhoffGlobalSection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib

open BirkhoffGlobalSection

theorem solution (μ c : ℝ) (_hμ0 : 0 < μ) (hμ1 : μ < 1) :
    leftCollisionPoint μ ∈ leftEnergyComponent μ c := by
  rw [leftEnergyComponent]
  apply mem_connectedComponentIn
  rw [regularEnergyLocus]
  constructor
  · -- leviCivitaHamiltonian μ c (leftCollisionPoint μ) = 0
    rw [leftCollisionPoint, leviCivitaHamiltonian, zNormSq, wNormSq,
        secondCollisionDistanceSq]
    simp
    rw [show (Real.sqrt (1 - μ)) ^ 2 = 1 - μ by
        rw [Real.sq_sqrt (by nlinarith [hμ1])]]
    ring
  · -- 0 < secondCollisionDistanceSq (leftCollisionPoint μ)
    rw [leftCollisionPoint, secondCollisionDistanceSq]
    simp
