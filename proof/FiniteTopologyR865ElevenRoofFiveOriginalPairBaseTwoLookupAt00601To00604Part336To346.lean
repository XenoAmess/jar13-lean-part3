module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00601To00604.Part336To346

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (2226, ⟨[1984, 1792, 1280, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1792, 1280, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (899, ⟨[1984, 1792, 1536, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1792, 1280, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (2200, ⟨[1984, 1792, 1536, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1536, 1792, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (579, ⟨[1984, 1792, 1792, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1792, 1280, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 1, 2, 0, 4, 3]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (2199, ⟨[1984, 1792, 1792, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1792, 1792, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (2182, ⟨[1984, 1920, 1280, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (855, ⟨[1984, 1920, 1536, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (2123, ⟨[1984, 1920, 1536, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1536, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (527, ⟨[1984, 1920, 1792, 2016, 1952, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route345 : Nat × TallRoofRelabeling :=
  (2122, ⟨[1984, 1920, 1792, 2016, 1952, 1792, 0, 0, 0, 0, 0], [1792, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344, route345]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00601To00604.Part336To346
