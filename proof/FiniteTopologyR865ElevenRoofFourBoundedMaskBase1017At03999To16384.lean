module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base1017At03999To16384

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (18941, ⟨[2016, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [2016, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (18940, ⟨[2016, 2016, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0], [2016, 2016, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (18939, ⟨[2016, 2016, 2016, 2016, 2016, 1920, 1920, 0, 0, 0, 0], [2016, 2016, 2016, 2016, 2016, 1920, 1920, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [96, 96, 96, 96, 96, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002]
def bank : WideRoofRowLookup := (.node 2618196032733161105529963777141768192 r001.2.observed
    (.node 2618196032733161096302088140659621888 r000.2.observed
    .empty
    .empty)
    (.node 2618196032733161110143901595382841344 r002.2.observed
    .empty
    .empty))

theorem exact_geometry :
    checkWideRoofPairRange 7 4 3999 16384 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_mask_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨3999, 16384, bank.targets, exact_geometry⟩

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

end FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base1017At03999To16384
