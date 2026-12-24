module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01306To01309.Part336To346

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (673, ⟨[1920, 1664, 1856, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1088, 1856, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 8, 7, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (2235, ⟨[1920, 1664, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1664, 1920, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (2275, ⟨[1920, 1920, 320, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1920, 1920, 320, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (2314, ⟨[1920, 1920, 1088, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1920, 1920, 1088, 1952, 2016, 1536, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (2250, ⟨[1920, 1920, 1088, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1920, 1920, 1088, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (1510, ⟨[1920, 1920, 1344, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1920, 1088, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (691, ⟨[1920, 1920, 1600, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1728, 1728, 1280, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 0, 1, 2, 3, 4]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (2243, ⟨[1920, 1920, 1600, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1920, 1920, 1600, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (343, ⟨[1920, 1920, 1856, 1952, 2016, 1536, 0, 0, 0, 0, 0], [1088, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 0, 1, 3, 4]⟩)

def route345 : Nat × TallRoofRelabeling :=
  (2234, ⟨[1920, 1920, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0], [1920, 1920, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344, route345]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01306To01309.Part336To346
