module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix05TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix05TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix05TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix05TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix05TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix05TopPart005

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked05 :
    ((prefixes 3 2).toArray.extract 5 6).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 5 6 = #[[0, 0, 0, 5, 3]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 5, 3]).map (fun column => (column, immediatePredecessors [0, 0, 0, 5, 3] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 10), (23, 20), (31, 24)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 5, 3] [0, 0, 0, 5, 3]).foldl CoverState.add initialCoverState =
      ⟨7, 1⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 5, 3]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches prefix05TopPart000 (joinTopBranches prefix05TopPart001 prefix05TopPart002)) (joinTopBranches prefix05TopPart003 (joinTopBranches prefix05TopPart004 prefix05TopPart005)))

#print axioms prefixChecked05

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
