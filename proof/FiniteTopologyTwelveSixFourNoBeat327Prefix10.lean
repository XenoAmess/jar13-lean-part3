module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix10TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix10TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix10TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix10TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix10TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix10TopPart005

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked10 :
    ((prefixes 3 2).toArray.extract 10 11).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 10 11 = #[[0, 0, 0, 6, 3]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 6, 3]).map (fun column => (column, immediatePredecessors [0, 0, 0, 6, 3] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 9), (23, 20), (31, 24)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 6, 3] [0, 0, 0, 6, 3]).foldl CoverState.add initialCoverState =
      ⟨7, 2⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 6, 3]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches prefix10TopPart000 (joinTopBranches prefix10TopPart001 prefix10TopPart002)) (joinTopBranches (joinTopBranches prefix10TopPart003 prefix10TopPart004) prefix10TopPart005))

#print axioms prefixChecked10

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
