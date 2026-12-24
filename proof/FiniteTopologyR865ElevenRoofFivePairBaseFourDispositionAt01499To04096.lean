module

public import FiniteTopologyR865ElevenRoofFivePairBaseFourModelBank
public import FiniteTopologyR865ElevenRoofFiveOriginalPairRangeAt01499To04096

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem certifiedAt01499To04096 :
    (FiniteTopology.R865OriginalElevenRoofCovers.PairRangeAt01499To04096.indexedLinks.map (fun link => (link.1, link.2.model))).all originalModelBank.check = true := by
  decide +kernel

#print axioms certifiedAt01499To04096

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseFourComplete
