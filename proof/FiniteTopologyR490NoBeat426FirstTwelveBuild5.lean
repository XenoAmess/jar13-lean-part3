module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock25
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock26

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426TwelveThen27 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 5) 4
      ((first426StartingState.add 12).add 24) (fun rest => first426Test (12 :: 27 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length (first426FromTwelve.drop 5) (2+2)
    ((first426StartingState.add 12).add 24) (fun rest => first426Test (12 :: 27 :: rest)) = true
  apply allCoverTopsSorted_from_first_choices
  intro address column identified
  have range : address < 9 := by
    have length : (first426FromTwelve.drop 5).length = 9 := by rw [first426FromTwelve_keys] <;> decide
    rw [← length]
    exact (List.getElem?_eq_some_iff.mp identified).choose
  interval_cases address
  · have expected : (first426FromTwelve.drop 5)[0]? = some (27, 24) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (27, 24) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then27
  · have expected : (first426FromTwelve.drop 5)[1]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then31
  · have expected : (first426FromTwelve.drop 5)[2]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then39
  · have expected : (first426FromTwelve.drop 5)[3]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then43
  · have expected : (first426FromTwelve.drop 5)[4]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then47
  · have expected : (first426FromTwelve.drop 5)[5]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then51
  · have expected : (first426FromTwelve.drop 5)[6]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then55
  · have expected : (first426FromTwelve.drop 5)[7]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then59
  · have expected : (first426FromTwelve.drop 5)[8]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    rw [List.drop_drop]
    exact first426TwelveThen27Then63

#print axioms first426TwelveThen27

end FiniteTopology.R490FloorChecks
