module

public import FiniteTopologyR490NoBeat426ElevenHigherSecond

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426OriginalChoice9 :
    (first426Candidates.drop 4) = (9, 9) :: first426Candidates.drop 5 := by
  decide +kernel

theorem first426AfterOriginalChoice9 :
    allCoverTopsSorted first426Base.length (first426Candidates.drop 4) 5
      (first426StartingState.add 9) (fun rest => first426Test (9 :: rest)) = true := by
  have numeric : noBeatPruned first426Base.length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      5 (first426Base ++ [9]) (first426Candidates.drop 4) (first426StartingState.add 9) = true := by
    decide +kernel
  have sorted : (first426Candidates.drop 4).Pairwise (fun x y => x.1 < y.1) := by
    decide +kernel
  have result := originalAllCoverTopsSorted_of_noBeatPruned 5
    (by decide : 4 ≤ 11+1) (by decide : (first426Base ++ [9]).length + 5 = 11+1) sorted numeric
  simpa only [first426Test, List.append_assoc, List.singleton_append] using result

#print axioms first426OriginalChoice9
#print axioms first426AfterOriginalChoice9

end FiniteTopology.R490FloorChecks
