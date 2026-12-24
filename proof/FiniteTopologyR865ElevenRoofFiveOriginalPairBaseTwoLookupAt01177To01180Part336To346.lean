module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01177To01180.Part336To346

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (2197, ⟨[1920, 1856, 1280, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1664, 1280, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (872, ⟨[1920, 1856, 1536, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1664, 1280, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (2322, ⟨[1920, 1856, 1536, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1536, 1920, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (548, ⟨[1920, 1856, 1792, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1664, 1280, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (2321, ⟨[1920, 1856, 1792, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1792, 1920, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (2182, ⟨[1920, 1984, 1280, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (855, ⟨[1920, 1984, 1536, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (2123, ⟨[1920, 1984, 1536, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1536, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (527, ⟨[1920, 1984, 1792, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route345 : Nat × TallRoofRelabeling :=
  (2122, ⟨[1920, 1984, 1792, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1792, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344, route345]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01177To01180.Part336To346
