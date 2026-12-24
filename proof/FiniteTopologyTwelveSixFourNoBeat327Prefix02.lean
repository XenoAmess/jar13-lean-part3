module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix02TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix02TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix02TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix02TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix02TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix02TopPart005

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked02 :
    ((prefixes 3 2).toArray.extract 2 3).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 2 3 = #[[0, 0, 0, 3, 6]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 3, 6]).map (fun column => (column, immediatePredecessors [0, 0, 0, 3, 6] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 12), (23, 17), (31, 24)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 3, 6] [0, 0, 0, 3, 6]).foldl CoverState.add initialCoverState =
      ⟨7, 2⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 3, 6]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches prefix02TopPart000 (joinTopBranches prefix02TopPart001 prefix02TopPart002)) (joinTopBranches (joinTopBranches prefix02TopPart003 prefix02TopPart004) prefix02TopPart005))

#print axioms prefixChecked02

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
