module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00718.Part336To339

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (635, ⟨[1856, 1984, 1664, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1856, 1344, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 2, 1, 4, 3]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (314, ⟨[1856, 1984, 1920, 1760, 1824, 1536, 0, 0, 0, 0, 0], [832, 896, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 2, 1, 3, 4]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (316, ⟨[1856, 1984, 1920, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1344, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 2, 1, 4, 3]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00718.Part336To339
