module

public import FiniteTopologyR490CoverGateDegreePruning
public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

def first426FromEleven : List (Nat × Nat) := first426Candidates.drop 6

theorem first426FromEleven_eq :
    first426FromEleven = (11, 11) :: first426FromTwelve := by
  decide +kernel

theorem original426ElevenThenAtLeastFourteen :
    allCoverTopsSorted first426Base.length first426UpperTail 5 (first426StartingState.add 11)
      (fun rest => first426Test (11 :: rest)) = true := by
  have numeric : noBeatPruned first426Base.length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      5 (first426Base ++ [11]) first426UpperTail (first426StartingState.add 11) = true := by
    decide +kernel
  have sorted : first426UpperTail.Pairwise (fun x y => x.1 < y.1) := by
    rw [first426UpperTail_exact]
    decide +kernel
  have result := originalAllCoverTopsSorted_of_noBeatPruned 5
    (by decide : 4 ≤ 11+1) (by decide : (first426Base ++ [11]).length + 5 = 11+1) sorted numeric
  simpa only [first426Test, List.append_assoc, List.singleton_append] using result

#print axioms first426FromEleven_eq
#print axioms original426ElevenThenAtLeastFourteen

end FiniteTopology.R490FloorChecks
