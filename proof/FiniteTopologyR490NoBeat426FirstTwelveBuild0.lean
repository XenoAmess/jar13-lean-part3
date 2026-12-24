module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426FirstTwelveBuild0Then0
public import FiniteTopologyR490NoBeat426FirstTwelveBuild0Then1
public import FiniteTopologyR490NoBeat426FirstTwelveBuild0Then2
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock5
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock6
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock7
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock8

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426TwelveThen12 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 0) 4
      ((first426StartingState.add 12).add 12) (fun rest => first426Test (12 :: 12 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length first426FromTwelve (2+2)
    ((first426StartingState.add 12).add 12) (fun rest => first426Test (12 :: 12 :: rest)) = true
  apply allCoverTopsSorted_from_first_choices
  intro address column identified
  have range : address < 14 := by
    have length : first426FromTwelve.length = 14 := by rw [first426FromTwelve_keys] <;> decide
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp identified).choose
  interval_cases address
  · have expected : first426FromTwelve[0]? = some (12, 12) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (12, 12) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then12
  · have expected : first426FromTwelve[1]? = some (13, 13) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (13, 13) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then13
  · have expected : first426FromTwelve[2]? = some (14, 14) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (14, 14) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then14
  · have expected : first426FromTwelve[3]? = some (15, 15) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (15, 15) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then15
  · have expected : first426FromTwelve[4]? = some (23, 20) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (23, 20) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then23
  · have expected : first426FromTwelve[5]? = some (27, 24) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (27, 24) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then27
  · have expected : first426FromTwelve[6]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then31
  · have expected : first426FromTwelve[7]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then39
  · have expected : first426FromTwelve[8]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then43
  · have expected : first426FromTwelve[9]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then47
  · have expected : first426FromTwelve[10]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then51
  · have expected : first426FromTwelve[11]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then55
  · have expected : first426FromTwelve[12]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then59
  · have expected : first426FromTwelve[13]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen12Then63

#print axioms first426TwelveThen12

end FiniteTopology.R490FloorChecks
