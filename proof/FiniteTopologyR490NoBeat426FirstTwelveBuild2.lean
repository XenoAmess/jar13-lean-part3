module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426FirstTwelveBuild2Then2
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock17
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock18
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock19
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock20

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426TwelveThen14 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 2) 4
      ((first426StartingState.add 12).add 14) (fun rest => first426Test (12 :: 14 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length (first426FromTwelve.drop 2) (2+2)
    ((first426StartingState.add 12).add 14) (fun rest => first426Test (12 :: 14 :: rest)) = true
  apply allCoverTopsSorted_from_first_choices
  intro address column identified
  have range : address < 12 := by
    have length : (first426FromTwelve.drop 2).length = 12 := by rw [first426FromTwelve_keys] <;> decide
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp identified).choose
  interval_cases address
  · have expected : (first426FromTwelve.drop 2)[0]? = some (14, 14) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (14, 14) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then14
  · have expected : (first426FromTwelve.drop 2)[1]? = some (15, 15) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (15, 15) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then15
  · have expected : (first426FromTwelve.drop 2)[2]? = some (23, 20) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (23, 20) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then23
  · have expected : (first426FromTwelve.drop 2)[3]? = some (27, 24) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (27, 24) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then27
  · have expected : (first426FromTwelve.drop 2)[4]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then31
  · have expected : (first426FromTwelve.drop 2)[5]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then39
  · have expected : (first426FromTwelve.drop 2)[6]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then43
  · have expected : (first426FromTwelve.drop 2)[7]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then47
  · have expected : (first426FromTwelve.drop 2)[8]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then51
  · have expected : (first426FromTwelve.drop 2)[9]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then55
  · have expected : (first426FromTwelve.drop 2)[10]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then59
  · have expected : (first426FromTwelve.drop 2)[11]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen14Then63

#print axioms first426TwelveThen14

end FiniteTopology.R490FloorChecks
