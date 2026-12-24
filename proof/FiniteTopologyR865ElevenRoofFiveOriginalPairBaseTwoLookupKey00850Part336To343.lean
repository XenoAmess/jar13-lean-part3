module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00850.Part336To343

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (1492, ⟨[1856, 1920, 1344, 1888, 1952, 1536, 0, 0, 0, 0, 0], [640, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (665, ⟨[1856, 1920, 1600, 1632, 1952, 1536, 0, 0, 0, 0, 0], [576, 832, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 1, 2, 0, 4, 3]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (667, ⟨[1856, 1920, 1600, 1888, 1952, 1536, 0, 0, 0, 0, 0], [576, 1856, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 1, 2, 0, 4, 3]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (3524, ⟨[1856, 1920, 1600, 1888, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1600, 1856, 1888, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (332, ⟨[1856, 1920, 1856, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1088, 896, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 1, 0, 2, 3, 4]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (342, ⟨[1856, 1920, 1856, 1888, 1952, 1536, 0, 0, 0, 0, 0], [576, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 1, 0, 2, 4, 3]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (3521, ⟨[1856, 1920, 1856, 1888, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1856, 1856, 1888, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00850.Part336To343
