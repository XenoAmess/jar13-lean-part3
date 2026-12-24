module

public import FiniteTopologyR865ElevenRoofFivePairBaseFourModelBank
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt00000To00212

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem certifiedAt00000To00212 :
    (FiniteTopology.R865OriginalElevenRoofCovers.PairRangeAt00000To00212.indexedLinks.map (fun link => (link.1, link.2.model))).all originalModelBank.check = true := by
  decide +kernel

#print axioms certifiedAt00000To00212

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete
