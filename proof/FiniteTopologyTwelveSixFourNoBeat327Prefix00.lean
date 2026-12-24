module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart005
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart006
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart007
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart008
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart009
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart010
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart011
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart012
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart013
public import FiniteTopologyTwelveSixFourNoBeat327Prefix00TopPart014

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked00 :
    ((prefixes 3 2).toArray.extract 0 1).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 0 1 = #[[0, 0, 0, 3, 3]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 3, 3]).map (fun column => (column, immediatePredecessors [0, 0, 0, 3, 3] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 12), (23, 20), (27, 24), (31, 28)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 3, 3] [0, 0, 0, 3, 3]).foldl CoverState.add initialCoverState =
      ⟨3, 3⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 3, 3]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches (joinTopBranches prefix00TopPart000 (joinTopBranches prefix00TopPart001 prefix00TopPart002)) (joinTopBranches (joinTopBranches prefix00TopPart003 prefix00TopPart004) (joinTopBranches prefix00TopPart005 prefix00TopPart006))) (joinTopBranches (joinTopBranches (joinTopBranches prefix00TopPart007 prefix00TopPart008) (joinTopBranches prefix00TopPart009 prefix00TopPart010)) (joinTopBranches (joinTopBranches prefix00TopPart011 prefix00TopPart012) (joinTopBranches prefix00TopPart013 prefix00TopPart014))))

#print axioms prefixChecked00

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
