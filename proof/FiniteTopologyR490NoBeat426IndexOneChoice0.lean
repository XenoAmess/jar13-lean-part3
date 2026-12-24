module

public import FiniteTopologyR490CoverGateIndexedFrontAssembly
public import FiniteTopologyR490NoBeat426IndexOneFirst0HigherSecond
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second0
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second1
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second2
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second3
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second4
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second5
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second6
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second7
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second8
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second9
public import FiniteTopologyR490NoBeat426IndexOneFirst0Second10

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426IndexOneChoiceAddress0 :
    archive426IndexOneChoices[0]? = some (3, 3) := by
  rw [archive426IndexOneChoices_eq] <;> decide +kernel

theorem archive426IndexOneChoice0 :
    allCoverTopsSorted (original426Base 1).length (archive426IndexOneChoices.drop 0) 5
      (archive426IndexOneState.add 3) (fun rest => archive426IndexOneTest (3 :: rest)) = true := by
  rw [allCoverTopsSorted_split_first _ 3 11]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply firstChoiceChecks_of_indexed
    intro relative found column identified
    rw [List.getElem?_drop] at identified
    interval_cases relative
    · have key : archive426IndexOneChoices[0]? = some (3, 3) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (3, 3) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second0
    · have key : archive426IndexOneChoices[1]? = some (5, 5) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (5, 5) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second1
    · have key : archive426IndexOneChoices[2]? = some (6, 6) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (6, 6) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second2
    · have key : archive426IndexOneChoices[3]? = some (7, 7) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (7, 7) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second3
    · have key : archive426IndexOneChoices[4]? = some (9, 9) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (9, 9) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second4
    · have key : archive426IndexOneChoices[5]? = some (10, 10) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (10, 10) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second5
    · have key : archive426IndexOneChoices[6]? = some (11, 11) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (11, 11) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second6
    · have key : archive426IndexOneChoices[7]? = some (12, 12) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (12, 12) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second7
    · have key : archive426IndexOneChoices[8]? = some (13, 13) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (13, 13) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second8
    · have key : archive426IndexOneChoices[9]? = some (14, 14) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (14, 14) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second9
    · have key : archive426IndexOneChoices[10]? = some (15, 15) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (15, 15) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst0Second10
  · rw [List.drop_drop]
    exact archive426IndexOneFirst0HigherSecond

#print axioms archive426IndexOneChoiceAddress0
#print axioms archive426IndexOneChoice0

end FiniteTopology.R490FloorChecks
