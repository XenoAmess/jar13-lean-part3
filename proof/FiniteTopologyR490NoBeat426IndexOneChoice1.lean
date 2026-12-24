module

public import FiniteTopologyR490CoverGateIndexedFrontAssembly
public import FiniteTopologyR490NoBeat426IndexOneFirst1HigherSecond
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second1
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second2
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second3
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second4
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second5
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second6
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second7
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second8
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second9
public import FiniteTopologyR490NoBeat426IndexOneFirst1Second10

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426IndexOneChoiceAddress1 :
    archive426IndexOneChoices[1]? = some (5, 5) := by
  rw [archive426IndexOneChoices_eq] <;> decide +kernel

theorem archive426IndexOneChoice1 :
    allCoverTopsSorted (original426Base 1).length (archive426IndexOneChoices.drop 1) 5
      (archive426IndexOneState.add 5) (fun rest => archive426IndexOneTest (5 :: rest)) = true := by
  rw [allCoverTopsSorted_split_first _ 3 10]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply firstChoiceChecks_of_indexed
    intro relative found column identified
    rw [List.getElem?_drop] at identified
    interval_cases relative
    · have key : archive426IndexOneChoices[1]? = some (5, 5) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (5, 5) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second1
    · have key : archive426IndexOneChoices[2]? = some (6, 6) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (6, 6) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second2
    · have key : archive426IndexOneChoices[3]? = some (7, 7) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (7, 7) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second3
    · have key : archive426IndexOneChoices[4]? = some (9, 9) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (9, 9) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second4
    · have key : archive426IndexOneChoices[5]? = some (10, 10) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (10, 10) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second5
    · have key : archive426IndexOneChoices[6]? = some (11, 11) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (11, 11) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second6
    · have key : archive426IndexOneChoices[7]? = some (12, 12) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (12, 12) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second7
    · have key : archive426IndexOneChoices[8]? = some (13, 13) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (13, 13) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second8
    · have key : archive426IndexOneChoices[9]? = some (14, 14) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (14, 14) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second9
    · have key : archive426IndexOneChoices[10]? = some (15, 15) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (15, 15) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst1Second10
  · rw [List.drop_drop]
    exact archive426IndexOneFirst1HigherSecond

#print axioms archive426IndexOneChoiceAddress1
#print axioms archive426IndexOneChoice1

end FiniteTopology.R490FloorChecks
