module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart004
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart005
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart006
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart007
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart008
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart009
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart010
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart011
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart012
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart013
public import FiniteTopologyTwelveSixFourNoBeat327Prefix06TopPart014

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked06 :
    ((prefixes 3 2).toArray.extract 6 7).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 6 7 = #[[0, 0, 0, 5, 5]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 5, 5]).map (fun column => (column, immediatePredecessors [0, 0, 0, 5, 5] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 10), (23, 18), (29, 24), (31, 26)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 5, 5] [0, 0, 0, 5, 5]).foldl CoverState.add initialCoverState =
      ⟨5, 5⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 5, 5]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches (joinTopBranches prefix06TopPart000 (joinTopBranches prefix06TopPart001 prefix06TopPart002)) (joinTopBranches (joinTopBranches prefix06TopPart003 prefix06TopPart004) (joinTopBranches prefix06TopPart005 prefix06TopPart006))) (joinTopBranches (joinTopBranches (joinTopBranches prefix06TopPart007 prefix06TopPart008) (joinTopBranches prefix06TopPart009 prefix06TopPart010)) (joinTopBranches (joinTopBranches prefix06TopPart011 prefix06TopPart012) (joinTopBranches prefix06TopPart013 prefix06TopPart014))))

#print axioms prefixChecked06

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
