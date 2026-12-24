module

public import FiniteTopologyR490NoBeat426FirstThirteen

public section

namespace FiniteTopology.R490FloorChecks

open CoverGate


theorem first426CompleteFromThirteen_of_twoThirteens
    (checked : allCoverTopsSorted first426Base.length first426FromThirteen 4
      ((first426StartingState.add 13).add 13) (fun rest => first426Test (13 :: 13 :: rest)) = true) :
    allCoverTopsSorted first426Base.length first426FromThirteen 6
      first426StartingState first426Test = true := by
  rw [first426FromThirteen_eq] at checked ⊢
  conv_lhs => rw [allCoverTopsSorted]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · conv_lhs => rw [allCoverTopsSorted]
    apply Bool.and_eq_true_iff.mpr
    exact ⟨checked, first426AfterOneThirteenHigherColumns⟩
  · exact original426FirstPrefixUpperTailCheck

#print axioms first426CompleteFromThirteen_of_twoThirteens

end FiniteTopology.R490FloorChecks
