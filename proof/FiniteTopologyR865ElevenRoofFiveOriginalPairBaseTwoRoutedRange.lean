module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def base : Rows := [0, 0, 0, 32, 32, 0]

structure RoutedRange where
  part : WideRoofPairRange 6 5 #[base]
  models : List (Nat × Rows)
  routes : IndexedRoofRouting 11 part.targets models

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
