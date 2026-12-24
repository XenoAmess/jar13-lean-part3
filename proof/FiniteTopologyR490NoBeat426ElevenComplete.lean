module

public import FiniteTopologyR490NoBeat426FirstTwelveComplete
public import FiniteTopologyR490NoBeat426ElevenThen11
public import FiniteTopologyR490NoBeat426ElevenThen12
public import FiniteTopologyR490NoBeat426ElevenThen13

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

theorem first426AfterEleven :
    allCoverTopsSorted first426Base.length first426FromEleven 5
      (first426StartingState.add 11) (fun rest => first426Test (11 :: rest)) = true := by
  rw [first426FromEleven_eq]
  conv_lhs => rw [allCoverTopsSorted]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simpa only [List.drop_zero, first426FromEleven_eq] using original426ElevenThen11
  · rw [first426FromTwelve_eq]
    conv_lhs => rw [allCoverTopsSorted]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simpa only [first426FromEleven_eq, first426FromTwelve_eq,
        List.drop_succ_cons, List.drop_zero] using original426ElevenThen12
    · rw [first426FromThirteen_eq]
      conv_lhs => rw [allCoverTopsSorted]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simpa only [first426FromEleven_eq, first426FromTwelve_eq, first426FromThirteen_eq,
          List.drop_succ_cons, List.drop_zero] using original426ElevenThen13
      · exact original426ElevenThenAtLeastFourteen

theorem first426CompleteFromEleven :
    allCoverTopsSorted first426Base.length (first426Candidates.drop 6) 6
      first426StartingState first426Test = true := by
  change allCoverTopsSorted first426Base.length first426FromEleven 6
    first426StartingState first426Test = true
  rw [first426FromEleven_eq]
  conv_lhs => rw [allCoverTopsSorted]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [← first426FromEleven_eq]
    exact first426AfterEleven
  · exact first426CompleteFromTwelve

theorem original426FirstPrefixComplete_of_firstSix
    (front : firstChoiceChecks first426Base.length 4 first426StartingState first426Test 6 first426Candidates =
      true) :
    prefixCheckCoveredSorted 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys first426Base =
      true := by
  change allCoverTopsSorted first426Base.length first426Candidates (4+2)
    first426StartingState first426Test = true
  rw [allCoverTopsSorted_split_first _ 4 6, front, first426CompleteFromEleven]
  rfl

#print axioms first426AfterEleven
#print axioms first426CompleteFromEleven
#print axioms original426FirstPrefixComplete_of_firstSix

end FiniteTopology.R490FloorChecks
