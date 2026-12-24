module

public import FiniteTopologyR865FourRoofOriginalEmptyProjectedBaseMasks

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks2012To2023

open Topology MaximalCensusReferee
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def original : Array Rows := #[[126, 124, 64, 112, 96, 64, 0], [126, 124, 80, 96, 0, 0, 0], [126, 124, 80, 96, 0, 64, 0], [126, 124, 80, 96, 64, 64, 0], [126, 124, 96, 96, 96, 0, 0], [126, 124, 96, 96, 96, 64, 0], [126, 124, 96, 112, 0, 0, 0], [126, 124, 96, 112, 0, 64, 0], [126, 124, 96, 112, 64, 0, 0], [126, 124, 96, 112, 64, 64, 0], [126, 124, 96, 112, 96, 0, 0], [126, 124, 96, 112, 96, 64, 0]]

theorem empty_full_range :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) original [] = true := by
  apply emptyProjectedBases_of_check
  decide +kernel

#print axioms empty_full_range

end FiniteTopology.R865OriginalElevenRoofFour.EmptyProjectedBases.OriginalRanks2012To2023
