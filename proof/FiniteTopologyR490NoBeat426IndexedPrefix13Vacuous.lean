module

public import FiniteTopologyR490NoBeat426ArchivedPrefixCheck
public import FiniteTopologyR490CoverGateMissingBit

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000

theorem original426PrefixAddress13 :
    (((prefixes 4 2).toArray.extract 0 14)[13]?) = some (original426Base 13) := by
  decide +kernel

theorem original426PrefixCheck13 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 13) = true := by
  rw [← prefixCheckCoveredSorted_eq]
  unfold prefixCheckCoveredSorted
  rw [allCoverTopsSorted_eq]
  · let bit : Fin (original426Base 13).length := ⟨5, by decide⟩
    apply allCoverTopsLast_true_of_missing_bit bit
    · decide +kernel
    · intro column listed
      have missing : ((nextMasks (original426Base 13)).map
        (fun col => (col, immediatePredecessors (original426Base 13) col))).all
        (fun col => !col.2.testBit 5) = true := by decide +kernel
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp missing column listed
  · exact (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)

#print axioms original426PrefixAddress13
#print axioms original426PrefixCheck13

end FiniteTopology.R490FloorChecks
