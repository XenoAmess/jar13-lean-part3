module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0079At08159To16384

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (11453, ⟨[384, 1952, 1952, 1984, 1984, 1664, 1792, 0, 0, 0, 0], [384, 1952, 1952, 1984, 1984, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (11455, ⟨[896, 1952, 1952, 1984, 1984, 1152, 1792, 0, 0, 0, 0], [896, 1952, 1952, 1984, 1984, 1152, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (11452, ⟨[1408, 1952, 1952, 1984, 1984, 1664, 1792, 0, 0, 0, 0], [1408, 1952, 1952, 1984, 1984, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (11454, ⟨[1920, 1952, 1952, 1984, 1984, 1152, 1792, 0, 0, 0, 0], [1920, 1952, 1952, 1984, 1984, 1152, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r004 : Nat × TallRoofRelabeling :=
  (11451, ⟨[1920, 1952, 1952, 1984, 1984, 1664, 1792, 0, 0, 0, 0], [1920, 1952, 1952, 1984, 1984, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [0, 32, 32, 64, 64, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003, r004]
def bank : WideRoofRowLookup := (.node 1828926325604781305013010072262934528 r002.2.observed
    (.node 1164312327712323350114362468413210624 r001.2.observed
    (.node 499698329819865432109203011982589952 r000.2.observed
    .empty
    .empty)
    .empty)
    (.node 2493540323497239241464913602403106816 r004.2.observed
    (.node 2493540323497239223018169528693555200 r003.2.observed
    .empty
    .empty)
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

theorem target_count : part.targets.length = 5 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0079At08159To16384
