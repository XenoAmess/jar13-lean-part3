module

public import FiniteTopologyR865OriginalNoBeat328FloorByRelabeling
public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.DirectPrefix WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Prefix4WitnessCheck (base : List Nat) (entry : Original328Transfer) : Bool :=
  entry.check base && (entry.donorBase == [0,0,0,3,15]) &&
    (listsNondecreasing (nextMasks [0,0,0,3,15]) 8).contains entry.donorTops

theorem original328_donor_of_prefix4_entry {base : List Nat} {entry : Original328Transfer}
    (h : original328Prefix4WitnessCheck base entry = true)
    (source : StrictOrder 13 (rowsFromLower 13 (base ++ entry.sourceTops))) :
    ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
      rows.length = 13 ∧
      R490FloorChecks.noBeatCheck 12 3 8 7 originalNoBeat13SmallSourceKeys originalNoBeat13SmallTargetRows rows = true ∧
      minimaDegreeSorted 13 3 rows = true ∧ Nonempty (CategoryOrder donor ≃o CategoryOrder source) := by
  simp only [original328Prefix4WitnessCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨check, baseEq⟩, tops⟩ := h
  have floor := originalNoBeat328Base4
  rw [prefixCheckFast_eq_list] at floor
  have tested := List.all_eq_true.mp floor entry.donorTops (List.contains_iff_mem.mp tops)
  apply original328_donor_of_checked_transfer check _ source
  simpa only [baseEq] using tested

#print axioms original328_donor_of_prefix4_entry

end FiniteTopology.WeakDeletionAddSixNoBeat
