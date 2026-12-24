module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0115

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (14465, ⟨[1536, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1536, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (14460, ⟨[1536, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1536, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (14463, ⟨[1664, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1664, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (14457, ⟨[1664, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1664, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r004 : Nat × TallRoofRelabeling :=
  (14461, ⟨[1792, 1728, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1792, 1728, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r005 : Nat × TallRoofRelabeling :=
  (14464, ⟨[1792, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1792, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r006 : Nat × TallRoofRelabeling :=
  (14459, ⟨[1792, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1792, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r007 : Nat × TallRoofRelabeling :=
  (14458, ⟨[1920, 1728, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1920, 1728, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r008 : Nat × TallRoofRelabeling :=
  (14462, ⟨[1920, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1920, 1856, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r009 : Nat × TallRoofRelabeling :=
  (14456, ⟨[1920, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], [1920, 1984, 2016, 2016, 2016, 1856, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [0, 64, 96, 96, 96, 64, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009]
def bank : WideRoofRowLookup := (.node 2327325996607192502281475656035336192 r005.2.observed
    (.node 2161172497134078018168499773500293120 r002.2.observed
    (.node 1995100127299378140737219679970394112 r001.2.observed
    (.node 1995018997660963534055523890965250048 r000.2.observed
    .empty
    .empty)
    .empty)
    (.node 2327244866968777895599779867030192128 r004.2.observed
    (.node 2161253626772492624850195562505437184 r003.2.observed
    .empty
    .empty)
    .empty))
    (.node 2493479496080306986394451538570379264 r008.2.observed
    (.node 2493398366441892379712755749565235200 r007.2.observed
    (.node 2327407126245607108963171445040480256 r006.2.observed
    .empty
    .empty)
    .empty)
    (.node 2493560625718721593076147327575523328 r009.2.observed
    .empty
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

theorem target_count : part.targets.length = 10 := rfl

#print axioms exact_geometry
#print axioms indexed_routes
#print axioms target_count

end FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0115
