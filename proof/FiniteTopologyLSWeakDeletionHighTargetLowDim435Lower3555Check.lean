module

public import FiniteTopologyLSWeakDeletionDoubleSupportMixedSlices
public import FiniteTopologyLSWeakDeletionSortedLayerUncachedScan
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMaskList

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

def lowDim435Lower3555 : Rows := [0, 0, 0, 0, 3, 5, 55]

def lowDim435Lower3555Options : List Nat :=
  [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 127]

theorem lowDim435Lower3555Options_eq :
    upperChoices lowDim435Lower3555 = lowDim435Lower3555Options := by decide +kernel

def lowDim435Lower3555Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible #[] chosen later

def lowDim435Lower3555After (masks : Rows) : List Nat :=
  masks.foldl lowDim435Lower3555Following lowDim435Lower3555Options

def lowDim435Lower3555Check (upper : Rows) : Bool :=
  !(twiceCovered 7 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (lowDim435Lower3555 ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

theorem lowDim435Lower3555Leaf_of_check {upper : Rows}
    (checked : lowDim435Lower3555Check upper = true) (bank : RelabelBank) (prep : RelabelLower) :
    doubleSupportMixedLeaf 7 12 (lowDimensionalPairPartitionCheck 2 12) bank prep
      lowDim435Lower3555 upper = true := by
  unfold lowDim435Lower3555Check at checked
  unfold doubleSupportMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at checked ⊢
  grind

#print axioms lowDim435Lower3555Options_eq
#print axioms lowDim435Lower3555Leaf_of_check

end FiniteTopology.HighTarget
