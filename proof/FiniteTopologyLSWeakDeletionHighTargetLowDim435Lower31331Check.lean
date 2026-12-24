module

public import FiniteTopologyLSWeakDeletionDoubleSupportMixedSlices
public import FiniteTopologyLSWeakDeletionSortedLayerUncachedScan
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMaskList

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

def lowDim435Lower31331 : Rows := [0, 0, 0, 0, 3, 13, 31]

def lowDim435Lower31331Options : List Nat :=
  [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 63, 127]

theorem lowDim435Lower31331Options_eq :
    upperChoices lowDim435Lower31331 = lowDim435Lower31331Options := by decide +kernel

def lowDim435Lower31331Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible #[] chosen later

def lowDim435Lower31331After (masks : Rows) : List Nat :=
  masks.foldl lowDim435Lower31331Following lowDim435Lower31331Options

def lowDim435Lower31331Check (upper : Rows) : Bool :=
  !(twiceCovered 7 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (lowDim435Lower31331 ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

theorem lowDim435Lower31331Leaf_of_check {upper : Rows}
    (checked : lowDim435Lower31331Check upper = true) (bank : RelabelBank) (prep : RelabelLower) :
    doubleSupportMixedLeaf 7 12 (lowDimensionalPairPartitionCheck 2 12) bank prep
      lowDim435Lower31331 upper = true := by
  unfold lowDim435Lower31331Check at checked
  unfold doubleSupportMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at checked ⊢
  grind

#print axioms lowDim435Lower31331Options_eq
#print axioms lowDim435Lower31331Leaf_of_check

end FiniteTopology.HighTarget
