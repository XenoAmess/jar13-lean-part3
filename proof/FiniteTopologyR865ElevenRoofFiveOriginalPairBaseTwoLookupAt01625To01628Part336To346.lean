module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01625To01628.Part336To346

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (579, ⟨[1984, 1792, 1280, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1792, 1280, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (581, ⟨[1984, 1792, 1536, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1536, 1792, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (551, ⟨[1984, 1792, 1536, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1536, 1792, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (569, ⟨[1984, 1792, 1792, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1792, 1792, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (550, ⟨[1984, 1792, 1792, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1792, 1792, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (527, ⟨[1984, 1920, 1280, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1280, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (528, ⟨[1984, 1920, 1536, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1536, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (464, ⟨[1984, 1920, 1536, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1536, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (506, ⟨[1984, 1920, 1792, 2016, 2016, 1536, 0, 0, 0, 0, 0], [1792, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route345 : Nat × TallRoofRelabeling :=
  (463, ⟨[1984, 1920, 1792, 2016, 2016, 1792, 0, 0, 0, 0, 0], [1792, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0], false, [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344, route345]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt01625To01628.Part336To346
