module

public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem prefixChecked17 :
    ((prefixes 3 2).toArray.extract 17 18).all
      (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true := by
  have oldAddress : (prefixes 3 2).toArray.extract 17 18 = #[[0, 0, 0, 7, 6]] := by
    decide +kernel
  have oldChoices : nextMasks [0, 0, 0, 7, 6] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [oldAddress, ← Array.all_toList]
  change [[0, 0, 0, 7, 6]].all (coveredPrefixAll 12 7 (archivedRowCheck 3 7 buckets)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, oldChoices]
  decide +kernel

#print axioms prefixChecked17

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
