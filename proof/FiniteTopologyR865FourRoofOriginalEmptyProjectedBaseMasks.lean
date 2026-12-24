module

public import FiniteTopologyR865FourRoofOriginalEarlyProjectedBaseGate
public import FiniteTopologyR865FourRoofDirectMaskPairLookup

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour

open Topology MaximalCensusReferee

def emptyProjectedBaseCheck (base : Rows) : Bool :=
  projectedBaseRejected base ||
    allFourRoofAttachmentsInPairRange 7 0 (2^7 * 2^7) base
      (fun row => !(tallRow 11 row && cleanRow 11 row) || (WideRoofRowLookup.empty : WideRoofRowLookup).check row)

/-- A projected base can be empty by the original gate or by a complete check
of admissible masks. Neither route calls a new cover or cocycle search. -/
theorem emptyProjectedBases_of_check {bases : Array Rows}
    (verified : bases.toList.all emptyProjectedBaseCheck = true) :
    checkWideRoofPairRange 7 4 0 (2^7 * 2^7) bases [] = true := by
  unfold checkWideRoofPairRange
  apply Array.all_eq_true'.mpr
  intro base listed
  have checked := List.all_eq_true.mp verified base (Array.mem_def.mp listed)
  unfold emptyProjectedBaseCheck at checked
  rcases Bool.or_eq_true_iff.mp checked with gate | masks
  · have singleton : (#[base] : Array Rows).all projectedBaseRejected = true := by
      apply Array.all_eq_true'.mpr
      intro candidate present
      rw [Array.mem_singleton.mp present]
      exact gate
    have shut := checkEmptyPairRange_of_rejected_projected_bases singleton 0 (2^7*2^7)
    exact Array.all_eq_true'.mp shut base (by simp)
  · have shut := checkFourRoofPairRange_of_mask_lookup (bank := WideRoofRowLookup.empty) masks
    exact Array.all_eq_true'.mp shut base (by simp)

#print axioms emptyProjectedBases_of_check

end FiniteTopology.R865OriginalElevenRoofFour
