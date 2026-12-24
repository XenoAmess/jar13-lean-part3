module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00783To00785.Part336To339

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (330, ⟨[1920, 1920, 1728, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1088, 1920, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 8, 7, 9, 10, 5, 2, 0, 1, 4, 3]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (251, ⟨[1920, 1920, 1984, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1280, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 8, 7, 9, 10, 5, 0, 1, 2, 4, 3]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (249, ⟨[1920, 1920, 1984, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1280, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 8, 7, 9, 10, 5, 0, 1, 2, 4, 3]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00783To00785.Part336To339
