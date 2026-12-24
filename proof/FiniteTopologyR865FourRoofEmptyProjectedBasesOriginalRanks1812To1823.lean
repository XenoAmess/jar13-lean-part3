module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks1812To1823

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[126, 32, 64, 112, 64, 0, 0], [126, 32, 64, 112, 96, 0, 0], [126, 32, 80, 96, 0, 0, 0], [126, 32, 80, 96, 64, 0, 0], [126, 32, 96, 112, 64, 0, 0], [126, 32, 112, 112, 64, 0, 0], [126, 32, 120, 0, 64, 0, 0], [126, 32, 120, 64, 64, 0, 0], [126, 32, 120, 64, 96, 0, 0], [126, 32, 120, 112, 64, 0, 0], [126, 40, 80, 32, 64, 0, 0], [126, 40, 112, 0, 64, 0, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks1812To1823
