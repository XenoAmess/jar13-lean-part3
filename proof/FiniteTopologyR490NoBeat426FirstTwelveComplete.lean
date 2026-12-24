module

public import FiniteTopologyR490CoverGateChoiceAssembly
public import FiniteTopologyR490NoBeat426ThirteenComplete
public import FiniteTopologyR490NoBeat426FirstTwelveBuild0
public import FiniteTopologyR490NoBeat426FirstTwelveBuild1
public import FiniteTopologyR490NoBeat426FirstTwelveBuild2
public import FiniteTopologyR490NoBeat426FirstTwelveBuild3
public import FiniteTopologyR490NoBeat426FirstTwelvePilot23Block0
public import FiniteTopologyR490NoBeat426FirstTwelveBuild5
public import FiniteTopologyR490NoBeat426FirstTwelveBuild6
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock28
public import FiniteTopologyR490NoBeat426FirstTwelveReplayBlock29

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

theorem first426WithTwelve :
    allCoverTopsSorted first426Base.length first426FromTwelve 5
      (first426StartingState.add 12) (fun rest => first426Test (12 :: rest)) = true := by
  change allCoverTopsSorted first426Base.length first426FromTwelve (3+2)
    (first426StartingState.add 12) (fun rest => first426Test (12 :: rest)) = true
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
    exact first426TwelveThen12
  · have expected : first426FromTwelve[1]? = some (13, 13) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (13, 13) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen13
  · have expected : first426FromTwelve[2]? = some (14, 14) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (14, 14) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen14
  · have expected : first426FromTwelve[3]? = some (15, 15) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (15, 15) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen15
  · have expected : first426FromTwelve[4]? = some (23, 20) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (23, 20) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen23
  · have expected : first426FromTwelve[5]? = some (27, 24) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (27, 24) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen27
  · have expected : first426FromTwelve[6]? = some (31, 28) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (31, 28) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen31
  · have expected : first426FromTwelve[7]? = some (39, 36) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (39, 36) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen39
  · have expected : first426FromTwelve[8]? = some (43, 40) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (43, 40) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen43
  · have expected : first426FromTwelve[9]? = some (47, 44) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (47, 44) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen47
  · have expected : first426FromTwelve[10]? = some (51, 48) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (51, 48) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen51
  · have expected : first426FromTwelve[11]? = some (55, 52) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (55, 52) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen55
  · have expected : first426FromTwelve[12]? = some (59, 56) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (59, 56) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen59
  · have expected : first426FromTwelve[13]? = some (63, 60) := by
      rw [first426FromTwelve_keys] <;> decide
    have keyed : column = (63, 60) := Option.some.inj (identified.symm.trans expected)
    subst column
    exact first426TwelveThen63

theorem first426CompleteFromTwelve :
    allCoverTopsSorted first426Base.length (first426Candidates.drop 7) 6
      first426StartingState first426Test = true := by
  change allCoverTopsSorted first426Base.length first426FromTwelve 6
    first426StartingState first426Test = true
  rw [first426FromTwelve_eq]
  conv_lhs => rw [allCoverTopsSorted]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [← first426FromTwelve_eq]
    exact first426WithTwelve
  · exact first426CompleteFromThirteen

theorem original426FirstPrefixComplete_of_firstSeven
    (front : firstChoiceChecks first426Base.length 4 first426StartingState first426Test 7 first426Candidates =
      true) :
    prefixCheckCoveredSorted 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys first426Base =
      true := by
  change allCoverTopsSorted first426Base.length first426Candidates (4+2)
    first426StartingState first426Test = true
  rw [allCoverTopsSorted_split_first _ 4 7, front, first426CompleteFromTwelve]
  rfl

#print axioms first426WithTwelve
#print axioms first426CompleteFromTwelve
#print axioms original426FirstPrefixComplete_of_firstSeven

end FiniteTopology.R490FloorChecks
