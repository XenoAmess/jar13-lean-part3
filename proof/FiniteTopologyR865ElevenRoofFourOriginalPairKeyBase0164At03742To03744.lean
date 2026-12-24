module

public import FiniteTopologyR865FourRoofDirectPairKeyLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.PairKey.Base0164At03742To03744

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (16304, ⟨[384, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [384, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (16306, ⟨[1152, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [1152, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (16303, ⟨[1408, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [1408, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (16305, ⟨[1664, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [1664, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r004 : Nat × TallRoofRelabeling :=
  (16302, ⟨[1920, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], [1920, 1888, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [0, 96, 96, 96, 96, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003, r004]
def bank : WideRoofRowLookup := (.node 1828885780597452690083756909613023232 r002.2.observed
    (.node 1496578781651223721857805144542937088 r001.2.observed
    (.node 499657784812536817179949849332678656 r000.2.observed
    .empty
    .empty)
    .empty)
    (.node 2493499778489910626535660439753195520 r004.2.observed
    (.node 2161192779543681658309708674683109376 r003.2.observed
    .empty
    .empty)
    .empty))

theorem exact_geometry :
    checkWideRoofPairRange 7 4 3742 3744 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_key_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨3742, 3744, bank.targets, exact_geometry⟩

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

end FiniteTopology.R865OriginalElevenRoofFour.PairKey.Base0164At03742To03744
