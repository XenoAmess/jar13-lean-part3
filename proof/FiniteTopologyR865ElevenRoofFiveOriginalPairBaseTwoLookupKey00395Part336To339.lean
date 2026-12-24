module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00395.Part336To339

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (638, ⟨[1920, 1984, 1600, 1952, 1824, 1536, 0, 0, 0, 0, 0], [1856, 1344, 384, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [8, 7, 6, 9, 10, 5, 0, 2, 1, 4, 3]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (309, ⟨[1920, 1984, 1856, 1696, 1824, 1536, 0, 0, 0, 0, 0], [832, 384, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 0, 2, 1, 3, 4]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (318, ⟨[1920, 1984, 1856, 1952, 1824, 1536, 0, 0, 0, 0, 0], [1344, 384, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 0, 2, 1, 4, 3]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00395.Part336To339
