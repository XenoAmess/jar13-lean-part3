module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0570To0581

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[48, 124, 64, 64, 32, 0, 0], [48, 124, 64, 96, 0, 0, 0], [48, 124, 64, 112, 0, 0, 0], [48, 124, 80, 96, 0, 0, 0], [48, 124, 120, 64, 0, 0, 0], [52, 88, 32, 64, 0, 0, 0], [52, 120, 0, 64, 0, 0, 0], [56, 124, 64, 0, 0, 0, 0], [64, 24, 96, 0, 0, 0, 0], [64, 24, 96, 0, 0, 64, 0], [64, 40, 80, 32, 64, 0, 0], [64, 40, 112, 0, 64, 0, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0570To0581
