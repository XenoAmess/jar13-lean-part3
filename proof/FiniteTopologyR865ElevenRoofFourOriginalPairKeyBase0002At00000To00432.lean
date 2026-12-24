module

public import FiniteTopologyR865FourRoofDirectPairKeyLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.PairKey.Base0002At00000To00432

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000



def base : Rows := [0, 0, 0, 0, 64, 64, 0]
def links : List (Nat × TallRoofRelabeling) := []
def bank : WideRoofRowLookup := .empty

theorem exact_geometry :
    checkWideRoofPairRange 7 4 0 432 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_key_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨0, 432, bank.targets, exact_geometry⟩

theorem bank_targets : part.targets = links.map (fun entry => entry.2.observed) := rfl

theorem checked_links : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (links.map (fun entry => (entry.1, entry.2.model))) := by
  rw [bank_targets]
  exact indexed_route_of_permutation_check checked_links

theorem target_count : part.targets.length = 0 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.PairKey.Base0002At00000To00432
