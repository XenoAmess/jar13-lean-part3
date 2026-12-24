module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00350To00391.Part336To345

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (4185, ⟨[1984, 1664, 1728, 1952, 1952, 1792, 0, 0, 0, 0, 0], [1664, 1728, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (4177, ⟨[1984, 1664, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], [1664, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (4184, ⟨[1984, 1920, 192, 1952, 1952, 1792, 0, 0, 0, 0, 0], [1920, 192, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route339 : Nat × TallRoofRelabeling :=
  (3892, ⟨[1984, 1920, 448, 1952, 1952, 1536, 0, 0, 0, 0, 0], [320, 1984, 1984, 1952, 1952, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route340 : Nat × TallRoofRelabeling :=
  (4182, ⟨[1984, 1920, 1216, 1952, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1216, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route341 : Nat × TallRoofRelabeling :=
  (1030, ⟨[1984, 1920, 1472, 1952, 1952, 1536, 0, 0, 0, 0, 0], [320, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route342 : Nat × TallRoofRelabeling :=
  (4179, ⟨[1984, 1920, 1728, 1952, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1728, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route343 : Nat × TallRoofRelabeling :=
  (212, ⟨[1984, 1920, 1984, 1952, 1952, 1536, 0, 0, 0, 0, 0], [384, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 1, 0, 2, 3, 4]⟩)

def route344 : Nat × TallRoofRelabeling :=
  (4176, ⟨[1984, 1920, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], [1920, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338, route339, route340, route341, route342, route343, route344]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00350To00391.Part336To345
