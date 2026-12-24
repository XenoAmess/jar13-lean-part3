module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix01TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix01TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix01TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix01TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix01TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix01TopPart005

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked01 :
    ((prefixes 3 2).toArray.extract 1 2).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 1 2 = #[[0, 0, 0, 3, 5]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 3, 5]).map (fun column => (column, immediatePredecessors [0, 0, 0, 3, 5] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 12), (23, 18), (31, 24)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 3, 5] [0, 0, 0, 3, 5]).foldl CoverState.add initialCoverState =
      ⟨7, 1⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 3, 5]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches prefix01TopPart000 (joinTopBranches prefix01TopPart001 prefix01TopPart002)) (joinTopBranches prefix01TopPart003 (joinTopBranches prefix01TopPart004 prefix01TopPart005)))

#print axioms prefixChecked01

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
