module

public import FiniteTopologyLSWeakDeletionDoubleSupportMixedSlices
public import FiniteTopologyLSWeakDeletionSortedLayerUncachedScan
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMaskList

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

def lowDim435Lower32331 : Rows := [0, 0, 0, 0, 3, 23, 31]

def lowDim435Lower32331Options : List Nat :=
  [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 63, 127]

theorem lowDim435Lower32331Options_eq :
    upperChoices lowDim435Lower32331 = lowDim435Lower32331Options := by decide +kernel

def lowDim435Lower32331Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible #[] chosen later

def lowDim435Lower32331After (masks : Rows) : List Nat :=
  masks.foldl lowDim435Lower32331Following lowDim435Lower32331Options

def lowDim435Lower32331Check (upper : Rows) : Bool :=
  !(twiceCovered 7 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (lowDim435Lower32331 ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

theorem lowDim435Lower32331Leaf_of_check {upper : Rows}
    (checked : lowDim435Lower32331Check upper = true) (bank : RelabelBank) (prep : RelabelLower) :
    doubleSupportMixedLeaf 7 12 (lowDimensionalPairPartitionCheck 2 12) bank prep
      lowDim435Lower32331 upper = true := by
  unfold lowDim435Lower32331Check at checked
  unfold doubleSupportMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at checked ⊢
  grind

#print axioms lowDim435Lower32331Options_eq
#print axioms lowDim435Lower32331Leaf_of_check

end FiniteTopology.HighTarget
