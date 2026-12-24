module

public import FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel
public import FiniteTopologyLSWeakDeletionCheckedRankPrefixGate
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerHintedLast
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel

@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure
open private absent_second_support from FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem scanFiltered_of_included_masks {cache : Array Bool} {count : Nat}
    {options prior allowed : Rows} {test : Rows → Bool}
    (allowedOption : ∀ mask ∈ options, mask ∈ allowed)
    (allowedPrior : ∀ mask ∈ prior, mask ∈ allowed)
    (check : ∀ masks : Rows, (∀ mask ∈ masks, mask ∈ allowed) → test masks = true) :
    scanFiltered cache count options prior test = true := by
  induction count generalizing options prior with
  | zero =>
    exact check _ (fun mask included => allowedPrior mask (by simpa using included))
  | succ count ih =>
    rw [scanFiltered.eq_2]
    apply List.all_eq_true.mpr
    intro first present
    apply ih
    · intro mask included
      exact allowedOption mask (List.mem_filter.mp included).1
    · intro mask included
      rcases List.mem_cons.mp included with rfl | included
      · exact allowedOption _ present
      · exact allowedPrior mask included

def r865OrdinaryFour534AbsentUpperSupport : List Rows := [
  [0, 0, 0, 0, 0, 3, 3, 127],
  [0, 0, 0, 0, 0, 3, 5, 127],
  [0, 0, 0, 0, 0, 3, 7, 127],
  [0, 0, 0, 0, 0, 3, 12, 127],
  [0, 0, 0, 0, 0, 3, 13, 127],
  [0, 0, 0, 0, 0, 3, 15, 127],
  [0, 0, 0, 0, 0, 3, 28, 127],
  [0, 0, 0, 0, 0, 3, 29, 127],
  [0, 0, 0, 0, 0, 3, 31, 127],
  [0, 0, 0, 0, 0, 3, 39, 127],
  [0, 0, 0, 0, 0, 3, 47, 127],
  [0, 0, 0, 0, 0, 7, 7, 127],
  [0, 0, 0, 0, 0, 7, 11, 127],
  [0, 0, 0, 0, 0, 7, 15, 127],
  [0, 0, 0, 0, 0, 7, 25, 127],
  [0, 0, 0, 0, 0, 7, 27, 127],
  [0, 0, 0, 0, 0, 7, 31, 127],
  [0, 0, 0, 0, 0, 7, 47, 127],
  [0, 0, 0, 0, 0, 15, 15, 127],
  [0, 0, 0, 0, 0, 15, 23, 127],
  [0, 0, 0, 0, 0, 15, 31, 127],
  [0, 0, 0, 0, 0, 31, 31, 127]
]

theorem r865OrdinaryFour534Scan_of_absentUpperSupport {initial : Rows}
    (listed : initial ∈ r865OrdinaryFour534AbsentUpperSupport)
    (direct : Rows → Bool) (bank : RelabelBank) (choose : Rows → RelabelLower)
    (witnesses : List RankPrefixWitness) :
    scanFilteredLast (commonCache initial) 4 (upperChoices initial) []
      (fun upper => rankPrefixRejects witnesses upper ||
        prunedMixedLeaf 8 12 direct bank (choose upper) initial upper) = true := by
  have absent : (upperChoices initial).all (fun mask => !mask.testBit 7) = true := by
    simp only [r865OrdinaryFour534AbsentUpperSupport, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rw [scanFilteredLast_eq]
  apply scanFiltered_of_included_masks (allowed := upperChoices initial)
  · exact fun _ present => present
  · simp
  · intro masks included
    have missing : ∀ mask ∈ masks, mask.testBit 7 = false := by
      intro mask present
      have disallowed := List.all_eq_true.mp absent mask (included mask present)
      cases h : mask.testBit 7 <;> simp [h] at disallowed ⊢
    have uncovered := absent_second_support missing (state := (0, 0)) (by simp)
    have needed : (2 ^ 8 - 1 : Nat).testBit 7 = true := by decide +kernel
    have noSupport : twiceCovered 8 (masks.foldl addCoverage (0,0)) = false := by
      cases accepted : twiceCovered 8 (masks.foldl addCoverage (0,0)) with
      | false => rfl
      | true =>
        have yes := (faceSubset_iff.mp accepted) 7 needed
        rw [uncovered] at yes
        contradiction
    simp only [prunedMixedLeaf, noSupport, Bool.not_false, Bool.true_or, Bool.or_true]

#print axioms r865OrdinaryFour534Scan_of_absentUpperSupport

end FiniteTopology.SortedLayerCatalogue
