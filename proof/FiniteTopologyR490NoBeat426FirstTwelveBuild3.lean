module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock21
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock22
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock23
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock24

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426TwelveThen15 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 3) 4
      ((first426StartingState.add 12).add 15) (fun rest => first426Test (12 :: 15 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length (first426FromTwelve.drop 3) (2+2)
    ((first426StartingState.add 12).add 15) (fun rest => first426Test (12 :: 15 :: rest)) = true
  apply allCoverTopsSorted_from_first_choices
  intro address column identified
  have range : address < 11 := by
    have length : (first426FromTwelve.drop 3).length = 11 := by rw [first426FromTwelve_keys] <;> decide
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp identified).choose
  interval_cases address
  · have expected : (first426FromTwelve.drop 3)[0]? = some (15, 15) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (15, 15) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then15
  · have expected : (first426FromTwelve.drop 3)[1]? = some (23, 20) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (23, 20) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then23
  · have expected : (first426FromTwelve.drop 3)[2]? = some (27, 24) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (27, 24) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then27
  · have expected : (first426FromTwelve.drop 3)[3]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then31
  · have expected : (first426FromTwelve.drop 3)[4]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then39
  · have expected : (first426FromTwelve.drop 3)[5]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then43
  · have expected : (first426FromTwelve.drop 3)[6]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then47
  · have expected : (first426FromTwelve.drop 3)[7]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then51
  · have expected : (first426FromTwelve.drop 3)[8]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then55
  · have expected : (first426FromTwelve.drop 3)[9]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then59
  · have expected : (first426FromTwelve.drop 3)[10]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen15Then63

#print axioms first426TwelveThen15

end FiniteTopology.R490FloorChecks
