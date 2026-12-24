module

public import FiniteTopologyR490CoverGateIndexedFrontAssembly
public import FiniteTopologyR490NoBeat426IndexOneFirst4HigherSecond
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second4
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second5
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second6
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second7
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second8
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second9
public import FiniteTopologyR490NoBeat426IndexOneFirst4Second10

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426IndexOneChoiceAddress4 :
    archive426IndexOneChoices[4]? = some (9, 9) := by
  rw [archive426IndexOneChoices_eq] <;> decide +kernel

theorem archive426IndexOneChoice4 :
    allCoverTopsSorted (original426Base 1).length (archive426IndexOneChoices.drop 4) 5
      (archive426IndexOneState.add 9) (fun rest => archive426IndexOneTest (9 :: rest)) = true := by
  rw [allCoverTopsSorted_split_first _ 3 7]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply firstChoiceChecks_of_indexed
    intro relative found column identified
    rw [List.getElem?_drop] at identified
    interval_cases relative
    · have key : archive426IndexOneChoices[4]? = some (9, 9) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (9, 9) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second4
    · have key : archive426IndexOneChoices[5]? = some (10, 10) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (10, 10) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second5
    · have key : archive426IndexOneChoices[6]? = some (11, 11) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (11, 11) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second6
    · have key : archive426IndexOneChoices[7]? = some (12, 12) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (12, 12) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second7
    · have key : archive426IndexOneChoices[8]? = some (13, 13) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (13, 13) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second8
    · have key : archive426IndexOneChoices[9]? = some (14, 14) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (14, 14) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second9
    · have key : archive426IndexOneChoices[10]? = some (15, 15) := by
        rw [archive426IndexOneChoices_eq] <;> decide +kernel
      have same : column = (15, 15) := Option.some.inj (identified.symm.trans key)
      subst column
      rw [List.drop_drop]
      exact archive426IndexOneFirst4Second10
  · rw [List.drop_drop]
    exact archive426IndexOneFirst4HigherSecond

#print axioms archive426IndexOneChoiceAddress4
#print axioms archive426IndexOneChoice4

end FiniteTopology.R490FloorChecks
