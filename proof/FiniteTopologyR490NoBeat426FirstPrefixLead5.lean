module

public import FiniteTopologyR490NoBeat426ElevenHigherSecond

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426OriginalChoice5 :
    (first426Candidates.drop 1) = (5, 5) :: first426Candidates.drop 2 := by
  decide +kernel

theorem first426AfterOriginalChoice5 :
    allCoverTopsSorted first426Base.length (first426Candidates.drop 1) 5
      (first426StartingState.add 5) (fun rest => first426Test (5 :: rest)) = true := by
  have numeric : noBeatPruned first426Base.length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      5 (first426Base ++ [5]) (first426Candidates.drop 1) (first426StartingState.add 5) = true := by
    decide +kernel
  have sorted : (first426Candidates.drop 1).Pairwise (fun x y => x.1 < y.1) := by
    decide +kernel
  have result := originalAllCoverTopsSorted_of_noBeatPruned 5
    (by decide : 4 ≤ 11+1) (by decide : (first426Base ++ [5]).length + 5 = 11+1) sorted numeric
  simpa only [first426Test, List.append_assoc, List.singleton_append] using result

#print axioms first426OriginalChoice5
#print axioms first426AfterOriginalChoice5

end FiniteTopology.R490FloorChecks
