module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterData

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

theorem lowDim435OriginalLowerTest_of_decreasing {initial perm : Rows}
    (permitted : perm ∈ lowerPermutations 4 3)
    (smaller : lexLess (movePrefix 7 initial perm) initial = true) :
    lowDim435OriginalLowerTest initial = true := by
  have noncanonical : canonicalLowerCheck 4 3 initial = false := by
    apply Bool.eq_false_iff.mpr
    intro canonical
    have check := List.all_eq_true.mp canonical perm permitted
    simp [smaller] at check
  simp [lowDim435OriginalLowerTest, noncanonical]

theorem lowDim435LowerPerm001 : [0, 1, 2, 3, 4, 6, 5] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm002 : [0, 1, 2, 3, 5, 4, 6] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm006 : [0, 1, 3, 2, 4, 5, 6] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm007 : [0, 1, 3, 2, 4, 6, 5] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm008 : [0, 1, 3, 2, 5, 4, 6] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm009 : [0, 1, 3, 2, 5, 6, 4] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm012 : [0, 2, 1, 3, 4, 5, 6] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm013 : [0, 2, 1, 3, 4, 6, 5] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm014 : [0, 2, 1, 3, 5, 4, 6] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm036 : [1, 0, 2, 3, 4, 5, 6] ∈ lowerPermutations 4 3 := by decide +kernel
theorem lowDim435LowerPerm098 : [2, 3, 0, 1, 5, 4, 6] ∈ lowerPermutations 4 3 := by decide +kernel

#print axioms lowDim435OriginalLowerTest_of_decreasing

end FiniteTopology.HighTarget
