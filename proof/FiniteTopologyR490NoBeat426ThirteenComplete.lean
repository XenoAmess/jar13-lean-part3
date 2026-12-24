module

public import FiniteTopologyR490NoBeat426ThirteenAssembly
public import FiniteTopologyR490NoBeat426Leaf131313
public import FiniteTopologyR490NoBeat426Leaf13131414
public import FiniteTopologyR490NoBeat426FirstAboveFourteen

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

private theorem first426FourteenTail :
    first426UpperTail = (14, 14) :: first426UpperTail.drop 1 := by
  decide +kernel

theorem first426AfterTwoThirteens :
    allCoverTopsSorted first426Base.length first426FromThirteen 4
      ((first426StartingState.add 13).add 13)
      (fun rest => first426Test (13 :: 13 :: rest)) = true := by
  rw [first426FromThirteen_eq]
  conv_lhs => rw [allCoverTopsSorted]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [← first426FromThirteen_eq]
    exact original426Leaf131313
  · conv_lhs => rw [first426FourteenTail]
    conv_lhs => rw [allCoverTopsSorted]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · conv_lhs => rw [allCoverTopsSorted]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · rw [← first426FourteenTail]
        exact original426Leaf13131414
      · exact first426WithOneFourteen
    · exact first426WithNoFourteen

theorem first426CompleteFromThirteen :
    allCoverTopsSorted first426Base.length (first426Candidates.drop 8) 6
      first426StartingState first426Test = true :=
  first426CompleteFromThirteen_of_twoThirteens first426AfterTwoThirteens

theorem original426FirstPrefixComplete_of_firstEight
    (front : firstChoiceChecks first426Base.length 4 first426StartingState first426Test 8 first426Candidates =
      true) :
    prefixCheckCoveredSorted 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys first426Base =
      true := by
  change allCoverTopsSorted first426Base.length first426Candidates (4+2)
    first426StartingState first426Test = true
  rw [allCoverTopsSorted_split_first _ 4 8, front, first426CompleteFromThirteen]
  rfl

#print axioms first426AfterTwoThirteens
#print axioms first426CompleteFromThirteen
#print axioms original426FirstPrefixComplete_of_firstEight

end FiniteTopology.R490FloorChecks
