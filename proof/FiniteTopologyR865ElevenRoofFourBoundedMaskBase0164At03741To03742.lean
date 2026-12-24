module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0164At03741To03742

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (16309, ⟨[384, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [384, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (16308, ⟨[1408, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [1408, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (16307, ⟨[1920, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [1920, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [0, 96, 96, 96, 96, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002]
def bank : WideRoofRowLookup := (.node 1828723521320623476720365331602735104 r001.2.observed
    (.node 499495525535707603816558271322390528 r000.2.observed
    .empty
    .empty)
    (.node 2493337519213081413172268861742907392 r002.2.observed
    .empty
    .empty))

theorem exact_geometry :
    checkWideRoofPairRange 7 4 3741 3742 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_mask_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨3741, 3742, bank.targets, exact_geometry⟩

theorem bank_targets : part.targets = links.map (fun entry => entry.2.observed) := rfl

theorem checked_links : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (links.map (fun entry => (entry.1, entry.2.model))) := by
  rw [bank_targets]
  exact indexed_route_of_permutation_check checked_links

theorem target_count : part.targets.length = 3 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0164At03741To03742
