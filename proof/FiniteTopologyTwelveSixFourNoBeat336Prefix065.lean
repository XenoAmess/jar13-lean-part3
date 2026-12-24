module

public import FiniteTopologyTwelveSixFourNoBeat336Data
public import FiniteTopologyTwelveSixFourPairTemplateCut

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open WeakDeletionLevelLayouts R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem prefixChecked065 :
    ((prefixes 3 3).toArray.extract 65 66).all
      (sixTipCoveredPrefix 3 buckets) = true := by
  have addressed : (prefixes 3 3).toArray.extract 65 66 = #[[0, 0, 0, 5, 15, 15]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 5, 15, 15] = [3, 5, 6, 7, 15, 63] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 5, 15, 15]].all (sixTipCoveredPrefix 3 buckets) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, sixTipCoveredPrefix, choices]
  decide +kernel

#print axioms prefixChecked065

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
