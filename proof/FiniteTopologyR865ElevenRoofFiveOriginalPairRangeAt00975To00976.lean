module

public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairRangeAt00975To00976

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 80000

def base : Rows := [0, 32, 32, 32, 32, 0]

def indexedLinks : List (Nat × TallRoofRelabeling) := [
    (118, ⟨[1728, 1760, 1760, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1152, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 1, 2, 3]⟩),
    (118, ⟨[1728, 1760, 2016, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1152, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 1, 3, 2]⟩),
    (117, ⟨[1728, 1760, 2016, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1664, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 1, 2, 3]⟩),
    (118, ⟨[1728, 2016, 1760, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1152, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 2, 3, 1]⟩),
    (117, ⟨[1728, 2016, 1760, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1664, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 2, 1, 3]⟩),
    (117, ⟨[1728, 2016, 2016, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1664, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 3, 1, 2]⟩),
    (116, ⟨[1728, 2016, 2016, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1920, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [8, 6, 7, 9, 10, 5, 0, 4, 1, 2, 3]⟩),
    (29, ⟨[1984, 1760, 1760, 1760, 1824, 1536, 0, 0, 0, 0, 0], [960, 960, 1088, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]⟩),
    (26, ⟨[1984, 1760, 1760, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1472, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 2, 4, 3]⟩),
    (26, ⟨[1984, 1760, 2016, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1472, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 3, 4, 2]⟩),
    (19, ⟨[1984, 1760, 2016, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1728, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 1, 4, 2, 3]⟩),
    (26, ⟨[1984, 2016, 1760, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1472, 1472, 1600, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 2, 3, 4, 1]⟩),
    (19, ⟨[1984, 2016, 1760, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1728, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 2, 4, 1, 3]⟩),
    (19, ⟨[1984, 2016, 2016, 1760, 1824, 1536, 0, 0, 0, 0, 0], [1728, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 3, 4, 1, 2]⟩),
    (8, ⟨[1984, 2016, 2016, 2016, 1824, 1536, 0, 0, 0, 0, 0], [1856, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0], true, [6, 7, 8, 9, 10, 5, 0, 4, 1, 2, 3]⟩)]

def targets : List Rows := indexedLinks.map (fun pair => pair.2.observed)

theorem exact_geometry :
    checkWideRoofPairRange 6 5 975 976 #[base] targets = true := by
  unfold checkWideRoofPairRange
  apply Array.all_eq_true'.mpr
  intro candidate listed
  have equal := Array.mem_singleton.mp listed
  subst candidate
  simp only [checkPairRangeCandidate, Std.HashSet.contains_ofList]
  decide +kernel

def part : WideRoofPairRange 6 5 #[base] := ⟨975, 976, targets, exact_geometry⟩

theorem checked_permutations : indexedLinks.all (fun pair => permutationCheck 11 pair.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (indexedLinks.map (fun pair => (pair.1, pair.2.model))) :=
  indexed_route_of_permutation_check checked_permutations

theorem target_count : part.targets.length = 15 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairRangeAt00975To00976
