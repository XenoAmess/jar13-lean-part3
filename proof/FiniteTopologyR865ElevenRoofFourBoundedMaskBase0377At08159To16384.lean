module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0377At08159To16384

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (17275, ⟨[1424, 1952, 1984, 2032, 384, 1664, 1792, 0, 0, 0, 0], [1424, 1952, 1984, 2032, 384, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (17274, ⟨[1936, 1952, 1984, 2032, 384, 1664, 1792, 0, 0, 0, 0], [1936, 1952, 1984, 2032, 384, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (17274, ⟨[1936, 1952, 1984, 2032, 896, 1152, 1792, 0, 0, 0, 0], [1936, 1952, 1984, 2032, 384, 1664, 1792, 0, 0, 0, 0], false, [1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (17273, ⟨[1936, 1952, 1984, 2032, 1408, 1664, 1792, 0, 0, 0, 0], [1936, 1952, 1984, 2032, 1408, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [16, 32, 64, 112, 0, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003]
def bank : WideRoofRowLookup := (.node 2514309520842072122502812704283033600 r002.2.observed
    (.node 2514309520842034362017693820830875648 r001.2.observed
    (.node 1849695522949576425565790290690703360 r000.2.observed
    .empty
    .empty)
    .empty)
    (.node 2514309520842109919881419735154294784 r003.2.observed
    .empty
    .empty))

theorem exact_geometry :
    checkWideRoofPairRange 7 4 8159 16384 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_mask_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨8159, 16384, bank.targets, exact_geometry⟩

theorem bank_targets : part.targets = links.map (fun entry => entry.2.observed) := rfl

theorem checked_links : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (links.map (fun entry => (entry.1, entry.2.model))) := by
  rw [bank_targets]
  exact indexed_route_of_permutation_check checked_links

theorem target_count : part.targets.length = 4 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0377At08159To16384
