module

public import FiniteTopologyR490CoverGateDegreePruning
public import FiniteTopologyR490NoBeat12LargeTargetKeys

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

def original426Base (address : Nat) : List Nat := ((prefixes 4 2)[address]?).getD []

def check426ArchivedBase (base : List Nat) : Bool :=
  noBeatPruned base.length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
    6 base ((nextMasks base).map fun col => (col, immediatePredecessors base col))
    ((coverColumns base base).foldl CoverState.add initialCoverState)

theorem original426Check_of_pruned {base : List Nat} (length : base.length = 6)
    (checked : check426ArchivedBase base = true) :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys base = true := by
  rw [← prefixCheckCoveredSorted_eq]
  unfold prefixCheckCoveredSorted
  have order : ((nextMasks base).map fun col => (col, immediatePredecessors base col)).Pairwise
      (fun p q => p.1 < q.1) :=
    (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)
  exact originalAllCoverTopsSorted_of_noBeatPruned 6 (by decide) (by omega) order checked

theorem original426PrefixCount : (prefixes 4 2).length = 143 := by
  decide +kernel

#print axioms original426Check_of_pruned
#print axioms original426PrefixCount

end FiniteTopology.R490FloorChecks
