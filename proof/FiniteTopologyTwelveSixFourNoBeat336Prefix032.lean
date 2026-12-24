module

public import FiniteTopologyTwelveSixFourNoBeat336Data
public import FiniteTopologyTwelveSixFourNoBeatFast

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open WeakDeletionLevelLayouts R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem prefixChecked032 :
    ((prefixes 3 3).toArray.extract 32 33).all
      (coveredPrefixAll 12 6 (archivedRowCheck 3 6 buckets)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 32 33 = #[[0, 0, 0, 3, 15, 15]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 3, 15, 15] = [3, 5, 6, 7, 15, 63] := by decide +kernel
  have checked :
      ((prefixes 3 3).toArray.extract 32 33).all
        (coveredPrefixAll 12 6 (archivedRowCheckFast 3 6 buckets)) = true := by
    rw [addressed, ← Array.all_toList]
    change [[0, 0, 0, 3, 15, 15]].all (coveredPrefixAll 12 6 (archivedRowCheckFast 3 6 buckets)) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
    decide +kernel
  simpa only [archivedRowCheckFast_eq] using checked

#print axioms prefixChecked032

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
