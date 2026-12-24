module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00799To00846.Part336To339

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def route336 : Nat × TallRoofRelabeling :=
  (646, ⟨[1984, 1792, 1728, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1344, 1344, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 2, 1, 0, 4, 3]⟩)

def route337 : Nat × TallRoofRelabeling :=
  (455, ⟨[1984, 1792, 1984, 1760, 1824, 1536, 0, 0, 0, 0, 0], [896, 896, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 1, 0, 2, 3, 4]⟩)

def route338 : Nat × TallRoofRelabeling :=
  (457, ⟨[1984, 1792, 1984, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1408, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 1, 0, 2, 4, 3]⟩)

def links : List (Nat × TallRoofRelabeling) := [route336, route337, route338]

theorem checked : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoLookupAt00799To00846.Part336To339
