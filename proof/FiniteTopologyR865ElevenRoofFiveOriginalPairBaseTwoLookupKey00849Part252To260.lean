module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00849.Part252To260

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route252 : Nat × TallRoofRelabeling :=
  (1566, ⟨[1984, 1792, 1344, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1280, 832, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route253 : Nat × TallRoofRelabeling :=
  (1575, ⟨[1984, 1792, 1344, 1888, 1952, 1536, 0, 0, 0, 0, 0], [768, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route254 : Nat × TallRoofRelabeling :=
  (730, ⟨[1984, 1792, 1600, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1280, 832, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 2, 1, 0, 3, 4]⟩)

def route255 : Nat × TallRoofRelabeling :=
  (734, ⟨[1984, 1792, 1600, 1888, 1952, 1536, 0, 0, 0, 0, 0], [768, 1856, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 8, 6, 9, 10, 5, 1, 2, 0, 4, 3]⟩)

def route256 : Nat × TallRoofRelabeling :=
  (3370, ⟨[1984, 1792, 1600, 1888, 1952, 1792, 0, 0, 0, 0, 0], [1792, 1600, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def route257 : Nat × TallRoofRelabeling :=
  (516, ⟨[1984, 1792, 1856, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1280, 896, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 1, 2, 0, 3, 4]⟩)

def route258 : Nat × TallRoofRelabeling :=
  (526, ⟨[1984, 1792, 1856, 1888, 1952, 1536, 0, 0, 0, 0, 0], [768, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [7, 6, 8, 9, 10, 5, 1, 2, 0, 4, 3]⟩)

def route259 : Nat × TallRoofRelabeling :=
  (3368, ⟨[1984, 1792, 1856, 1888, 1952, 1792, 0, 0, 0, 0, 0], [1792, 1856, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0], false, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def links : List (Nat × TallRoofRelabeling) := [route252, route253, route254, route255, route256, route257, route258, route259]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupKey00849.Part252To260
