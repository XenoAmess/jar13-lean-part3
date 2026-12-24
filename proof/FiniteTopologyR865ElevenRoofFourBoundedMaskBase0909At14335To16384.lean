module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0909At14335To16384

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (18906, ⟨[2000, 2000, 2016, 2016, 1792, 1920, 1920, 0, 0, 0, 0], [2000, 2000, 2016, 2016, 1792, 1920, 1920, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (18905, ⟨[2000, 2000, 2016, 2016, 1920, 1920, 1920, 0, 0, 0, 0], [2000, 2000, 2016, 2016, 1920, 1920, 1920, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [80, 80, 96, 96, 0, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001]
def bank : WideRoofRowLookup := (.node 2597416704094212890244843331972497408 r001.2.observed
    (.node 2597416704094203445511877592682070016 r000.2.observed
    .empty
    .empty)
    .empty)

theorem exact_geometry :
    checkWideRoofPairRange 7 4 14335 16384 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_mask_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨14335, 16384, bank.targets, exact_geometry⟩

theorem bank_targets : part.targets = links.map (fun entry => entry.2.observed) := rfl

theorem checked_links : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (links.map (fun entry => (entry.1, entry.2.model))) := by
  rw [bank_targets]
  exact indexed_route_of_permutation_check checked_links

theorem target_count : part.targets.length = 2 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0909At14335To16384
