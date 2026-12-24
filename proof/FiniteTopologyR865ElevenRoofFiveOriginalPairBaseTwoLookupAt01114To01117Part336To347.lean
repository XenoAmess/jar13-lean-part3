module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01114To01117.Part336To347

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (2125, ⟨[1984, 1408, 1536, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1280, 1664, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 9, 8, 10]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (1576, ⟨[1984, 1408, 1792, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1856, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 1, 2, 0, 3, 4]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (2197, ⟨[1984, 1664, 1280, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1664, 1280, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (2128, ⟨[1984, 1664, 1536, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1536, 1664, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (735, ⟨[1984, 1664, 1792, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1856, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 1, 2, 0, 3, 4]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (2124, ⟨[1984, 1664, 1792, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1792, 1664, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (2182, ⟨[1984, 1920, 1280, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (855, ⟨[1984, 1920, 1536, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (2123, ⟨[1984, 1920, 1536, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1536, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route345 : Nat × TallRoofRelabeling :=
  (527, ⟨[1984, 1920, 1792, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route346 : Nat × TallRoofRelabeling :=
  (2122, ⟨[1984, 1920, 1792, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1792, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344, route345, route346]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01114To01117.Part336To347
