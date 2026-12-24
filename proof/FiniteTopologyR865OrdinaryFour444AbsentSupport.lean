module

public import FiniteTopologyR865OrdinaryFourLocalGeometry
public import FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel

@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure
open private absent_second_support from FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel

private theorem compatibleScan_of_allowed {options : List Nat} {cache : Array Bool}
    {count minimum : Nat} {prior : Rows} {test : Rows → Bool}
    (earlier : ∀ m ∈ prior, m ∈ options)
    (checked : ∀ masks : Rows, (∀ m ∈ masks, m ∈ options) → test masks = true) :
    scanCompatibleMasks options cache count minimum prior test = true := by
  induction count generalizing minimum prior with
  | zero => exact checked _ (fun m h => earlier m (List.mem_reverse.mp h))
  | succ count ih =>
      rw [scanCompatibleMasks.eq_2]
      apply List.all_eq_true.mpr
      intro mask present
      have nextAllowed : ∀ m ∈ mask :: prior, m ∈ options := by
        intro m member
        rcases List.mem_cons.mp member with rfl | own
        · exact present
        · exact earlier m own
      have branch := ih (minimum := mask) nextAllowed
      simp only [branch, Bool.or_true]

/-- A lower label absent from every allowed upper support rules out a full compatible fibre. -/
theorem ordinaryFourGeometryScan_of_absent_label
    {initial : Rows} {label : Nat} {accept : Rows → Rows → Bool}
    {witnesses : List RankPrefixWitness}
    (bounded : label < initial.length)
    (absence : (upperChoices initial).all (fun m => !m.testBit label) = true) :
    scanCompatibleMasks (upperChoices initial) (commonCache initial) 4 0 []
      (ordinaryFourGeometryLeaf initial.length accept witnesses initial) = true := by
  apply compatibleScan_of_allowed (earlier := by simp)
  intro masks allowed
  have missing : ∀ m ∈ masks, m.testBit label = false := by
    intro m hm
    have rejected := List.all_eq_true.mp absence m (allowed m hm)
    cases h : m.testBit label <;> simp [h] at rejected ⊢
  have noSecond := absent_second_support missing (state := (0,0)) (by simp)
  have needed : (2 ^ initial.length - 1).testBit label = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using bounded
  have impossible : twiceCovered initial.length (masks.foldl addCoverage (0,0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have found := (faceSubset_iff.mp hit) label needed
    rw [noSecond] at found
    contradiction
  simp only [ordinaryFourGeometryLeaf, impossible, Bool.not_false, Bool.true_or, Bool.or_true]

#print axioms ordinaryFourGeometryScan_of_absent_label

end FiniteTopology.SortedLayerCatalogue