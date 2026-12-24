module

public import FiniteTopologyR865OrdinaryEightObservedDepthCheck
public import ThirteenNoBeatFilteredTables
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals00
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals01
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals02
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals03
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals04
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals05
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals06
public import FiniteTopologyR865OrdinaryEightObservedDepthLiterals07
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open WeakTwoThirteenEightDepthBanks WeakDeletionDepthOutcome

set_option maxHeartbeats 0
set_option maxRecDepth 45000

theorem known_checked_A3B7 (chunk : Fin 14) :
    (ThirteenNoBeatLayout.A3B7.known chunk).all (checkObserved 3 7) = true := by
  fin_cases chunk
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem all_observed_checked_A3B7 :
    (ThirteenNoBeatLayout.observed 3 7).all (checkObserved 3 7) = true := by
  change (ThirteenNoBeatLayout.A3B7.observed).all (checkObserved 3 7) = true
  rw [ThirteenNoBeatLayout.A3B7.observed,List.all_flatMap]
  exact List.all_eq_true.mpr (fun chunk _ => known_checked_A3B7 chunk)

#print axioms all_observed_checked_A3B7

end FiniteTopology.WeakTwoThirteenEightTallBoundary
