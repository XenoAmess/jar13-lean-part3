module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0468At06077To16384

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (17727, ⟨[1952, 1728, 2032, 2032, 1856, 384, 1536, 0, 0, 0, 0], [1936, 1744, 2016, 2016, 1664, 1856, 1536, 0, 0, 0, 0], true, [7, 8, 9, 10, 5, 6, 4, 0, 1, 2, 3]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (18365, ⟨[1952, 1728, 2032, 2032, 1856, 1408, 1536, 0, 0, 0, 0], [1952, 1728, 2032, 2032, 1856, 1408, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (18363, ⟨[1952, 1856, 2032, 2032, 1984, 384, 1536, 0, 0, 0, 0], [1952, 1856, 2032, 2032, 1984, 384, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (18362, ⟨[1952, 1856, 2032, 2032, 1984, 1408, 1536, 0, 0, 0, 0], [1952, 1856, 2032, 2032, 1984, 1408, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r004 : Nat × TallRoofRelabeling :=
  (17726, ⟨[1952, 1984, 2032, 2032, 1856, 384, 1536, 0, 0, 0, 0], [1936, 2000, 2016, 2016, 1664, 1856, 1536, 0, 0, 0, 0], true, [7, 8, 9, 10, 5, 6, 4, 0, 1, 2, 3]⟩)
def r005 : Nat × TallRoofRelabeling :=
  (18364, ⟨[1952, 1984, 2032, 2032, 1856, 1408, 1536, 0, 0, 0, 0], [1952, 1984, 2032, 2032, 1856, 1408, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r006 : Nat × TallRoofRelabeling :=
  (18361, ⟨[1952, 1984, 2032, 2032, 1984, 384, 1536, 0, 0, 0, 0], [1952, 1984, 2032, 2032, 1984, 384, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r007 : Nat × TallRoofRelabeling :=
  (18359, ⟨[1952, 1984, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], [1952, 1984, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r008 : Nat × TallRoofRelabeling :=
  (18360, ⟨[1952, 1984, 2032, 2032, 1984, 1408, 1536, 0, 0, 0, 0], [1952, 1984, 2032, 2032, 1984, 1408, 1536, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)
def r009 : Nat × TallRoofRelabeling :=
  (18358, ⟨[1952, 1984, 2032, 2032, 1984, 1664, 1792, 0, 0, 0, 0], [1952, 1984, 2032, 2032, 1984, 1664, 1792, 0, 0, 0, 0], false, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩)

def base : Rows := [32, 64, 112, 112, 64, 0, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009]
def bank : WideRoofRowLookup := (.node 2535099005541166400828033417546301440 r005.2.observed
    (.node 2535017875902761201985815220412481536 r002.2.observed
    (.node 2534936746264337187464641839536013312 r001.2.observed
    (.node 2534936746264337150571153692116910080 r000.2.observed
    .empty
    .empty)
    .empty)
    (.node 2535099005541166363934545270127198208 r004.2.observed
    (.node 2535017875902761238879303367831584768 r003.2.observed
    .empty
    .empty)
    .empty))
    (.node 2535099005541175845560999156836728832 r008.2.observed
    (.node 2535099005541175836342130719609323520 r007.2.observed
    (.node 2535099005541175808667511009417625600 r006.2.observed
    .empty
    .empty)
    .empty)
    (.node 2535099005541175854788874793318875136 r009.2.observed
    .empty
    .empty)))

theorem exact_geometry :
    checkWideRoofPairRange 7 4 6077 16384 #[base] bank.targets = true := by
  apply checkFourRoofPairRange_of_mask_lookup
  decide +kernel

def part : WideRoofPairRange 7 4 #[base] := ⟨6077, 16384, bank.targets, exact_geometry⟩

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

end FiniteTopology.R865OriginalElevenRoofFour.BoundedMask.Base0468At06077To16384
