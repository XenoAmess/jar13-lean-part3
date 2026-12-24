module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0544To0555

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[36, 120, 32, 64, 64, 0, 0], [36, 120, 32, 80, 64, 0, 0], [40, 80, 96, 0, 0, 0, 0], [40, 80, 96, 0, 64, 0, 0], [40, 80, 96, 32, 64, 0, 0], [40, 80, 112, 32, 64, 0, 0], [40, 80, 120, 32, 64, 0, 0], [40, 84, 0, 32, 64, 0, 0], [40, 96, 112, 0, 64, 0, 0], [40, 112, 112, 0, 64, 0, 0], [40, 112, 120, 0, 64, 0, 0], [40, 124, 80, 32, 64, 0, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0544To0555
