module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00863To00911.Part336To348

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (1336, ⟨[1984, 1408, 1984, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1408, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (1292, ⟨[1984, 1664, 192, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1664, 192, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (1290, ⟨[1984, 1664, 1216, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1664, 1216, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (1288, ⟨[1984, 1664, 1728, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1664, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (1280, ⟨[1984, 1664, 1984, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1664, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (1287, ⟨[1984, 1920, 192, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1920, 192, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (1333, ⟨[1984, 1920, 448, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1920, 1984, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (1285, ⟨[1984, 1920, 1216, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1216, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (1029, ⟨[1984, 1920, 1472, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1344, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route345 : Nat × TallRoofRelabeling :=
  (1282, ⟨[1984, 1920, 1728, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route346 : Nat × TallRoofRelabeling :=
  (211, ⟨[1984, 1920, 1984, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1408, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 1, 0, 2, 4, 3]⟩)

def route347 : Nat × TallRoofRelabeling :=
  (1279, ⟨[1984, 1920, 1984, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344, route345, route346, route347]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00863To00911.Part336To348
