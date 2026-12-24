module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0971To0982

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[80, 124, 96, 96, 0, 64, 0], [80, 124, 96, 96, 64, 0, 0], [80, 124, 96, 96, 64, 64, 0], [80, 124, 96, 112, 0, 0, 0], [80, 124, 96, 112, 0, 64, 0], [80, 124, 96, 112, 64, 64, 0], [80, 124, 104, 0, 64, 64, 0], [80, 124, 120, 96, 0, 0, 0], [80, 124, 120, 96, 0, 64, 0], [80, 124, 120, 96, 64, 64, 0], [84, 104, 0, 0, 64, 64, 0], [84, 104, 0, 32, 64, 0, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0971To0982
