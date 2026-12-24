module

public import FiniteTopologyR490NoBeat426ArchivedPrefixCheck
public import FiniteTopologyR490CoverGateMissingBit

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000

theorem original426PrefixCheck_of_local_absence (base : List Nat) (bit : Fin base.length)
    (initialAbsent : ((coverColumns base base).foldl CoverState.add
      initialCoverState).twice.testBit bit.val = false)
    (choicesAbsent : ((nextMasks base).map
      (fun col => (col, immediatePredecessors base col))).all
      (fun col => !col.2.testBit bit.val) = true) :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys base = true := by
  rw [← prefixCheckCoveredSorted_eq]
  unfold prefixCheckCoveredSorted
  rw [allCoverTopsSorted_eq]
  · apply allCoverTopsLast_true_of_missing_bit bit
    · exact initialAbsent
    · intro column listed
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp choicesAbsent column listed
  · exact (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)

#print axioms original426PrefixCheck_of_local_absence

end FiniteTopology.R490FloorChecks
