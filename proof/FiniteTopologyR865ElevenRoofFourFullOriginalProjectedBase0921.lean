module

public import FiniteTopologyR865FourRoofDirectMaskPairLookup
public import FiniteTopologyR865IndexedWideRoofPairRangeRoutes

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0921

open MaximalCensusReferee R865TallRoofPermutationRoute

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def r000 : Nat × TallRoofRelabeling :=
  (15181, ⟨[1872, 2016, 2016, 1904, 1536, 1856, 1536, 0, 0, 0, 0], [768, 1984, 2032, 2032, 1152, 1984, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 4, 6, 5, 0, 1, 2, 3]⟩)
def r001 : Nat × TallRoofRelabeling :=
  (16879, ⟨[1872, 2016, 2016, 1904, 1792, 1856, 1536, 0, 0, 0, 0], [768, 2016, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 6, 4, 5, 0, 1, 2, 3]⟩)
def r002 : Nat × TallRoofRelabeling :=
  (15180, ⟨[1872, 2016, 2016, 2032, 1536, 1856, 1536, 0, 0, 0, 0], [1792, 1984, 2032, 2032, 1152, 1984, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 4, 6, 5, 0, 1, 2, 3]⟩)
def r003 : Nat × TallRoofRelabeling :=
  (16878, ⟨[1872, 2016, 2016, 2032, 1792, 1856, 1536, 0, 0, 0, 0], [1792, 2016, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 6, 4, 5, 0, 1, 2, 3]⟩)
def r004 : Nat × TallRoofRelabeling :=
  (15169, ⟨[2000, 2016, 2016, 1904, 1536, 1856, 1536, 0, 0, 0, 0], [896, 1984, 2032, 2032, 1152, 1984, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 4, 6, 5, 0, 1, 2, 3]⟩)
def r005 : Nat × TallRoofRelabeling :=
  (16867, ⟨[2000, 2016, 2016, 1904, 1792, 1856, 1536, 0, 0, 0, 0], [896, 2016, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 6, 4, 5, 0, 1, 2, 3]⟩)
def r006 : Nat × TallRoofRelabeling :=
  (15168, ⟨[2000, 2016, 2016, 2032, 1536, 1856, 1536, 0, 0, 0, 0], [1920, 1984, 2032, 2032, 1152, 1984, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 4, 6, 5, 0, 1, 2, 3]⟩)
def r007 : Nat × TallRoofRelabeling :=
  (18359, ⟨[2000, 2016, 2016, 2032, 1664, 1856, 1536, 0, 0, 0, 0], [1952, 1984, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 6, 4, 5, 0, 1, 2, 3]⟩)
def r008 : Nat × TallRoofRelabeling :=
  (16866, ⟨[2000, 2016, 2016, 2032, 1792, 1856, 1536, 0, 0, 0, 0], [1920, 2016, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 6, 4, 5, 0, 1, 2, 3]⟩)
def r009 : Nat × TallRoofRelabeling :=
  (18455, ⟨[2000, 2016, 2016, 2032, 1920, 1856, 1536, 0, 0, 0, 0], [1952, 2016, 2032, 2032, 1984, 1152, 1792, 0, 0, 0, 0], true, [7, 8, 9, 10, 6, 4, 5, 0, 1, 2, 3]⟩)

def base : Rows := [80, 96, 96, 112, 0, 64, 0]
def links : List (Nat × TallRoofRelabeling) := [r000, r001, r002, r003, r004, r005, r006, r007, r008, r009]
def bank : WideRoofRowLookup := (.node 2597426845282080307559886349207076864 r005.2.observed
    (.node 2431273345828289747094813054886477824 r002.2.observed
    (.node 2431273345808965823446910466672033792 r001.2.observed
    (.node 2431273345808946933980978988091179008 r000.2.observed
    .empty
    .empty)
    .empty)
    (.node 2597426845282061418093954870626222080 r004.2.observed
    (.node 2431273345828308636560744533467332608 r003.2.observed
    .empty
    .empty)
    .empty))
    (.node 2597426845301423120673720416002375680 r008.2.observed
    (.node 2597426845301413675940754676711948288 r007.2.observed
    (.node 2597426845301404231207788937421520896 r006.2.observed
    .empty
    .empty)
    .empty)
    (.node 2597426845301432565406686155292803072 r009.2.observed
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

end FiniteTopology.R865OriginalElevenRoofFour.FullProjectedBase.Base0921
