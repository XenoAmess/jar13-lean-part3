module

public import FiniteTopologyR490NoBeat426ElevenHigherSecond

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426OriginalChoice7 :
    (first426Candidates.drop 3) = (7, 7) :: first426Candidates.drop 4 := by
  decide +kernel

theorem first426AfterOriginalChoice7 :
    allCoverTopsSorted first426Base.length (first426Candidates.drop 3) 5
      (first426StartingState.add 7) (fun rest => first426Test (7 :: rest)) = true := by
  have numeric : noBeatPruned first426Base.length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      5 (first426Base ++ [7]) (first426Candidates.drop 3) (first426StartingState.add 7) = true := by
    decide +kernel
  have sorted : (first426Candidates.drop 3).Pairwise (fun x y => x.1 < y.1) := by
    decide +kernel
  have result := originalAllCoverTopsSorted_of_noBeatPruned 5
    (by decide : 4 ≤ 11+1) (by decide : (first426Base ++ [7]).length + 5 = 11+1) sorted numeric
  simpa only [first426Test, List.append_assoc, List.singleton_append] using result

#print axioms first426OriginalChoice7
#print axioms first426AfterOriginalChoice7

end FiniteTopology.R490FloorChecks
