module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix07TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix07TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix07TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix07TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix07TopPart004

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked07 :
    ((prefixes 3 2).toArray.extract 7 8).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 7 8 = #[[0, 0, 0, 5, 6]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 5, 6]).map (fun column => (column, immediatePredecessors [0, 0, 0, 5, 6] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 10), (23, 17), (31, 24)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 5, 6] [0, 0, 0, 5, 6]).foldl CoverState.add initialCoverState =
      ⟨7, 4⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 5, 6]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches prefix07TopPart000 (joinTopBranches prefix07TopPart001 prefix07TopPart002)) (joinTopBranches prefix07TopPart003 prefix07TopPart004))

#print axioms prefixChecked07

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
