module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart005
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart006
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart007
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart008
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart009
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart010
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart011
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart012
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart013
public import FiniteTopologyTwelveSixFourNoBeat327Prefix12TopPart014

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked12 :
    ((prefixes 3 2).toArray.extract 12 13).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 12 13 = #[[0, 0, 0, 6, 6]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 6, 6]).map (fun column => (column, immediatePredecessors [0, 0, 0, 6, 6] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 9), (23, 17), (30, 24), (31, 25)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 6, 6] [0, 0, 0, 6, 6]).foldl CoverState.add initialCoverState =
      ⟨6, 6⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 6, 6]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches (joinTopBranches prefix12TopPart000 (joinTopBranches prefix12TopPart001 prefix12TopPart002)) (joinTopBranches (joinTopBranches prefix12TopPart003 prefix12TopPart004) (joinTopBranches prefix12TopPart005 prefix12TopPart006))) (joinTopBranches (joinTopBranches (joinTopBranches prefix12TopPart007 prefix12TopPart008) (joinTopBranches prefix12TopPart009 prefix12TopPart010)) (joinTopBranches (joinTopBranches prefix12TopPart011 prefix12TopPart012) (joinTopBranches prefix12TopPart013 prefix12TopPart014))))

#print axioms prefixChecked12

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
