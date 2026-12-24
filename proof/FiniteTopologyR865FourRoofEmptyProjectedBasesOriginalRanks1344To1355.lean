module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks1344To1355

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[112, 112, 120, 64, 96, 64, 0], [112, 112, 120, 96, 0, 0, 0], [112, 112, 120, 96, 0, 64, 0], [112, 112, 120, 96, 64, 0, 0], [112, 112, 120, 96, 64, 64, 0], [112, 112, 120, 96, 96, 0, 0], [112, 112, 120, 96, 96, 64, 0], [112, 112, 120, 112, 0, 0, 0], [112, 112, 120, 112, 0, 64, 0], [112, 112, 120, 112, 64, 64, 0], [112, 112, 120, 112, 96, 0, 0], [112, 112, 120, 112, 96, 64, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks1344To1355
