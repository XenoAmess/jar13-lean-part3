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

theorem known_checked_A3B5 (chunk : Fin 32) :
    (ThirteenNoBeatLayout.A3B5.known chunk).all (checkObserved 3 5) = true := by
  fin_cases chunk
  · exact check_a3b5i0000
  · exact check_a3b5i0096
  · exact check_a3b5i0192
  · rfl
  · exact check_a3b5i0384
  · rfl
  · rfl
  · rfl
  · exact check_a3b5i0768
  · exact check_a3b5i0864
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact check_a3b5i1536
  · exact check_a3b5i1632
  · exact check_a3b5i1728
  · exact check_a3b5i1824
  · exact check_a3b5i1920
  · exact check_a3b5i2016
  · exact check_a3b5i2112
  · rfl
  · rfl
  · exact check_a3b5i2400
  · exact check_a3b5i2496
  · exact check_a3b5i2592
  · exact check_a3b5i2688
  · exact check_a3b5i2784
  · exact check_a3b5i2880
  · exact check_a3b5i2976

theorem all_observed_checked_A3B5 :
    (ThirteenNoBeatLayout.observed 3 5).all (checkObserved 3 5) = true := by
  change (ThirteenNoBeatLayout.A3B5.observed).all (checkObserved 3 5) = true
  rw [ThirteenNoBeatLayout.A3B5.observed,List.all_flatMap]
  exact List.all_eq_true.mpr (fun chunk _ => known_checked_A3B5 chunk)

#print axioms all_observed_checked_A3B5

end FiniteTopology.WeakTwoThirteenEightTallBoundary
