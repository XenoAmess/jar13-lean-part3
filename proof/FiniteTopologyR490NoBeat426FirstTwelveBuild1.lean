module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426FirstTwelveBuild1Then1
public import FiniteTopologyR490NoBeat426FirstTwelveBuild1Then2
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock12
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock13
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock14
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock15

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426TwelveThen13 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 1) 4
      ((first426StartingState.add 12).add 13) (fun rest => first426Test (12 :: 13 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length (first426FromTwelve.drop 1) (2+2)
    ((first426StartingState.add 12).add 13) (fun rest => first426Test (12 :: 13 :: rest)) = true
  apply allCoverTopsSorted_from_first_choices
  intro address column identified
  have range : address < 13 := by
    have length : (first426FromTwelve.drop 1).length = 13 := by rw [first426FromTwelve_keys] <;> decide
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp identified).choose
  interval_cases address
  · have expected : (first426FromTwelve.drop 1)[0]? = some (13, 13) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (13, 13) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then13
  · have expected : (first426FromTwelve.drop 1)[1]? = some (14, 14) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (14, 14) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then14
  · have expected : (first426FromTwelve.drop 1)[2]? = some (15, 15) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (15, 15) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then15
  · have expected : (first426FromTwelve.drop 1)[3]? = some (23, 20) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (23, 20) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then23
  · have expected : (first426FromTwelve.drop 1)[4]? = some (27, 24) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (27, 24) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then27
  · have expected : (first426FromTwelve.drop 1)[5]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then31
  · have expected : (first426FromTwelve.drop 1)[6]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then39
  · have expected : (first426FromTwelve.drop 1)[7]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then43
  · have expected : (first426FromTwelve.drop 1)[8]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then47
  · have expected : (first426FromTwelve.drop 1)[9]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then51
  · have expected : (first426FromTwelve.drop 1)[10]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then55
  · have expected : (first426FromTwelve.drop 1)[11]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then59
  · have expected : (first426FromTwelve.drop 1)[12]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen13Then63

#print axioms first426TwelveThen13

end FiniteTopology.R490FloorChecks
