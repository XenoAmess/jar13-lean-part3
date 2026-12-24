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

theorem known_checked_A3B3 (chunk : Fin 68) :
    (ThirteenNoBeatLayout.A3B3.known chunk).all (checkObserved 3 3) = true := by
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
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact check_a3b3i3456
  · exact check_a3b3i3552
  · rfl
  · rfl
  · exact check_a3b3i3840
  · rfl
  · rfl
  · rfl
  · exact check_a3b3i4224
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact check_a3b3i4992
  · rfl
  · exact check_a3b3i5184
  · exact check_a3b3i5280
  · rfl
  · exact check_a3b3i5472
  · rfl
  · rfl
  · exact check_a3b3i5760
  · exact check_a3b3i5856
  · rfl
  · rfl
  · rfl
  · exact check_a3b3i6240
  · exact check_a3b3i6336
  · rfl

theorem all_observed_checked_A3B3 :
    (ThirteenNoBeatLayout.observed 3 3).all (checkObserved 3 3) = true := by
  change (ThirteenNoBeatLayout.A3B3.observed).all (checkObserved 3 3) = true
  rw [ThirteenNoBeatLayout.A3B3.observed,List.all_flatMap]
  exact List.all_eq_true.mpr (fun chunk _ => known_checked_A3B3 chunk)

#print axioms all_observed_checked_A3B3

end FiniteTopology.WeakTwoThirteenEightTallBoundary
