module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock27
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock28

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426TwelveThen31 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 6) 4
      ((first426StartingState.add 12).add 28) (fun rest => first426Test (12 :: 31 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length (first426FromTwelve.drop 6) (2+2)
    ((first426StartingState.add 12).add 28) (fun rest => first426Test (12 :: 31 :: rest)) = true
  apply allCoverTopsSorted_from_first_choices
  intro address column identified
  have range : address < 8 := by
    have length : (first426FromTwelve.drop 6).length = 8 := by rw [first426FromTwelve_keys] <;> decide
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp identified).choose
  interval_cases address
  · have expected : (first426FromTwelve.drop 6)[0]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then31
  · have expected : (first426FromTwelve.drop 6)[1]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then39
  · have expected : (first426FromTwelve.drop 6)[2]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then43
  · have expected : (first426FromTwelve.drop 6)[3]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then47
  · have expected : (first426FromTwelve.drop 6)[4]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then51
  · have expected : (first426FromTwelve.drop 6)[5]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then55
  · have expected : (first426FromTwelve.drop 6)[6]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then59
  · have expected : (first426FromTwelve.drop 6)[7]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen31Then63

#print axioms first426TwelveThen31

end FiniteTopology.R490FloorChecks
