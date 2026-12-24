module

public import FiniteTopologyR865OriginalNoBeat328FloorByRelabeling

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks WeakDeletionLevelLayouts

def original328CheckDonor (base tops : List Nat) : Bool :=
  noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 (base ++ tops))

theorem original328_transfer_of_donor_bank {sourceBase donorBase : List Nat}
    {bank : List (List Nat)} {entry : Original328Transfer}
    (routes : entry.check sourceBase = true) (baseEq : entry.donorBase = donorBase)
    (member : entry.donorTops ∈ bank) (bankChecked : bank.all (original328CheckDonor donorBase) = true)
    (source : StrictOrder 13 (rowsFromLower 13 (sourceBase ++ entry.sourceTops))) :
    ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
      rows.length = 13 ∧
      R490FloorChecks.noBeatCheck 12 3 8 7 originalNoBeat13SmallSourceKeys
        originalNoBeat13SmallTargetRows rows = true ∧
      minimaDegreeSorted 13 3 rows = true ∧
      Nonempty (CategoryOrder donor ≃o CategoryOrder source) := by
  apply original328_donor_of_checked_transfer routes _ source
  simpa only [original328CheckDonor, baseEq] using List.all_eq_true.mp bankChecked entry.donorTops member

theorem original328_direct_use_of_donor_bank {base tops : List Nat} {bank : List (List Nat)}
    (member : tops ∈ bank) (bankChecked : bank.all (original328CheckDonor base) = true)
    (source : StrictOrder 13 (rowsFromLower 13 (base ++ tops)))
    (sorted : minimaDegreeSorted 13 3 (rowsFromLower 13 (base ++ tops)) = true) :
    ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
      rows.length = 13 ∧
      R490FloorChecks.noBeatCheck 12 3 8 7 originalNoBeat13SmallSourceKeys
        originalNoBeat13SmallTargetRows rows = true ∧
      minimaDegreeSorted 13 3 rows = true ∧
      Nonempty (CategoryOrder donor ≃o CategoryOrder source) := by
  have checked := List.all_eq_true.mp bankChecked tops member
  simp only [original328CheckDonor, noBeatCheckFast_eq, rowsFromLowerFast_eq] at checked
  exact ⟨_, source, by simp [rowsFromLower], checked, sorted, ⟨OrderIso.refl _⟩⟩

#print axioms original328_transfer_of_donor_bank
#print axioms original328_direct_use_of_donor_bank

end FiniteTopology.WeakDeletionAddSixNoBeat
