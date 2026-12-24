module

public import FiniteTopologyTwelveSixFourPrefixTopBranchJoin
public import FiniteTopologyTwelveSixFourNoBeat327Prefix11TopPart000
public import FiniteTopologyTwelveSixFourNoBeat327Prefix11TopPart001
public import FiniteTopologyTwelveSixFourNoBeat327Prefix11TopPart002
public import FiniteTopologyTwelveSixFourNoBeat327Prefix11TopPart003
public import FiniteTopologyTwelveSixFourNoBeat327Prefix11TopPart004

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefixChecked11 :
    ((prefixes 3 2).toArray.extract 11 12).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 11 12 = #[[0, 0, 0, 6, 5]] := by
    decide +kernel
  have oldPairs : (nextMasks [0, 0, 0, 6, 5]).map (fun column => (column, immediatePredecessors [0, 0, 0, 6, 5] column)) = [(3, 3), (5, 5), (6, 6), (7, 7), (15, 9), (23, 18), (31, 24)] := by
    decide +kernel
  have oldState : (coverColumns [0, 0, 0, 6, 5] [0, 0, 0, 6, 5]).foldl CoverState.add initialCoverState =
      ⟨7, 4⟩ := rfl
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 6, 5]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldPairs, oldState]
  exact (joinTopBranches (joinTopBranches prefix11TopPart000 (joinTopBranches prefix11TopPart001 prefix11TopPart002)) (joinTopBranches prefix11TopPart003 prefix11TopPart004))

#print axioms prefixChecked11

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
