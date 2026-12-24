module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairRangeSmallPilot

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 80000

def base : Rows := [0, 32, 32, 32, 32, 0]

def indexedLinks : List (Nat × TallRoofRelabeling) := [
    (394, ⟨[1664, 1632, 1632, 1888, 1952, 1536, 0, 0, 0, 0, 0], [1536, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (394, ⟨[1664, 1632, 1888, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1536, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 1, 3, 2, 4]⟩),
    (390, ⟨[1664, 1632, 1888, 1888, 1952, 1536, 0, 0, 0, 0, 0], [1792, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (394, ⟨[1664, 1888, 1632, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1536, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 2, 3, 1, 4]⟩),
    (390, ⟨[1664, 1888, 1632, 1888, 1952, 1536, 0, 0, 0, 0, 0], [1792, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 2, 1, 3, 4]⟩),
    (390, ⟨[1664, 1888, 1888, 1632, 1952, 1536, 0, 0, 0, 0, 0], [1792, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 3, 1, 2, 4]⟩),
    (372, ⟨[1664, 1888, 1888, 1888, 1952, 1536, 0, 0, 0, 0, 0], [1920, 896, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (150, ⟨[1920, 1632, 1632, 1632, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (143, ⟨[1920, 1632, 1632, 1888, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (143, ⟨[1920, 1632, 1888, 1632, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 3, 2, 4]⟩),
    (123, ⟨[1920, 1632, 1888, 1888, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (143, ⟨[1920, 1888, 1632, 1632, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 2, 3, 1, 4]⟩),
    (123, ⟨[1920, 1888, 1632, 1888, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 2, 1, 3, 4]⟩),
    (123, ⟨[1920, 1888, 1888, 1632, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 3, 1, 2, 4]⟩),
    (84, ⟨[1920, 1888, 1888, 1888, 1952, 1536, 0, 0, 0, 0, 0], [896, 1088, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (4683, ⟨[1920, 1888, 1888, 1888, 1952, 1792, 0, 0, 0, 0, 0], [896, 1088, 2016, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]⟩)]

def targets : List Rows := indexedLinks.map (fun pair => pair.2.observed)

theorem exact_geometry :
    checkWideRoofPairRange 6 5 913 914 #[base] targets = true := by
  unfold checkWideRoofPairRange
  apply Array.all_eq_true'.mpr
  intro candidate listed
  have equal := Array.mem_singleton.mp listed
  subst candidate
  simp only [checkPairRangeCandidate, Std.HashSet.contains_ofList]
  decide +kernel

def part : WideRoofPairRange 6 5 #[base] := ⟨913, 914, targets, exact_geometry⟩

theorem checked_permutations : indexedLinks.all (fun pair => permutationCheck 11 pair.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (indexedLinks.map (fun pair => (pair.1, pair.2.model))) :=
  indexed_route_of_permutation_check checked_permutations

theorem target_count : part.targets.length = 16 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairRangeSmallPilot
