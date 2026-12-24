module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0158

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (16258, ⟨[1536, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], [1536, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (16250, ⟨[1536, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], [1536, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (16254, ⟨[1536, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], [1536, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (16256, ⟨[1664, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], [1664, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r004 : Nat × TallRoofRelabeling :=
  (16249, ⟨[1664, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], [1664, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r005 : Nat × TallRoofRelabeling :=
  (16252, ⟨[1664, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], [1664, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r006 : Nat × TallRoofRelabeling :=
  (16257, ⟨[1792, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], [1792, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r007 : Nat × TallRoofRelabeling :=
  (16249, ⟨[1792, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], [1664, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], false, [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10]⟩)
def r008 : Nat × TallRoofRelabeling :=
  (16253, ⟨[1792, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], [1792, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r009 : Nat × TallRoofRelabeling :=
  (16255, ⟨[1920, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], [1920, 2000, 2016, 1904, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r010 : Nat × TallRoofRelabeling :=
  (16248, ⟨[1920, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], [1920, 2000, 2016, 2032, 1728, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r011 : Nat × TallRoofRelabeling :=
  (16251, ⟨[1920, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], [1920, 2000, 2016, 2032, 1856, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [0, 80, 96, 112, 64, 64, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009, r010, r011]
def bank : WideRoofRowLookup := (.node 2327417267433472167407571436107202560 r006.2.observed
    (.node 2161263767960357683294595553572159488 r003.2.observed
    (.node 1995110268506576567562487998541987840 r001.2.observed
    (.node 1995110268487243199181619671037116416 r000.2.observed
    .empty
    .empty)
    (.node 1995110268506586012295453737832415232 r002.2.observed
    .empty
    .empty))
    (.node 2161263767979700496408429620367458304 r005.2.observed
    (.node 2161263767979691051675463881077030912 r004.2.observed
    .empty
    .empty)
    .empty))
    (.node 2493570766906586651520547318642245632 r009.2.observed
    (.node 2327417267452814980521405502902501376 r008.2.observed
    (.node 2327417267452805535788439763612073984 r007.2.observed
    .empty
    .empty)
    .empty)
    (.node 2493570766925929464634381385437544448 r011.2.observed
    (.node 2493570766925920019901415646147117056 r010.2.observed
    .empty
    .empty)
    .empty)))

theorem exact_geometry :
    checkWideRoofPairRange 7 4 0 16384 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_mask_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨0, 16384, bank.targets, exact_geometry⟩

theorem bank_targets : part.targets = links.map (fun entry => entry.2.observed) := rfl

theorem checked_links : links.all (fun entry => permutationCheck 11 entry.2) = true := by
  decide +kernel

theorem indexed_routes :
    IndexedRoofRouting 11 part.targets (links.map (fun entry => (entry.1, entry.2.model))) := by
  rw [bank_targets]
  exact indexed_route_of_permutation_check checked_links

theorem target_count : part.targets.length = 12 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0158
