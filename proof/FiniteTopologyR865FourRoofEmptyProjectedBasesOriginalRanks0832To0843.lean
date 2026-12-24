module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0832To0843

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[68, 120, 0, 112, 96, 0, 0], [68, 120, 0, 112, 96, 64, 0], [68, 120, 64, 32, 64, 0, 0], [68, 120, 64, 32, 96, 0, 0], [68, 120, 64, 48, 0, 0, 0], [68, 120, 64, 64, 64, 64, 0], [68, 120, 64, 64, 96, 0, 0], [68, 120, 64, 64, 96, 64, 0], [68, 120, 64, 96, 96, 0, 0], [68, 120, 64, 96, 96, 64, 0], [68, 120, 64, 112, 0, 0, 0], [68, 120, 64, 112, 0, 64, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks0832To0843
