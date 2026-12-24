module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00460.Part336To339

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (331, ⟨[1856, 1856, 1728, 1952, 1824, 1536, 0, 0, 0, 0, 0], [1088, 1920, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 2, 0, 1, 4, 3]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (246, ⟨[1856, 1856, 1984, 1696, 1824, 1536, 0, 0, 0, 0, 0], [768, 1472, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 0, 1, 2, 3, 4]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (250, ⟨[1856, 1856, 1984, 1952, 1824, 1536, 0, 0, 0, 0, 0], [1280, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 0, 1, 2, 4, 3]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00460.Part336To339
