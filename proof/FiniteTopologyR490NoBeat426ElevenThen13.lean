module

public import FiniteTopologyR490NoBeat426ElevenHigherSecond

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem original426ElevenThen13 :
    allCoverTopsSorted first426Base.length (first426FromEleven.drop 2) 4 ((first426StartingState.add 11).add 13) (fun rest => first426Test (11 :: 13 :: rest)) = true := by
  have numeric : noBeatPruned first426Base.length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      4 (first426Base ++ [11, 13]) (first426FromEleven.drop 2) ((first426StartingState.add 11).add 13) = true := by
    decide +kernel
  have sorted : (first426FromEleven.drop 2).Pairwise (fun x y => x.1 < y.1) := by
    rw [first426FromEleven_eq, first426FromTwelve_eq, first426FromThirteen_eq, first426UpperTail_exact]
    decide +kernel
  have result := originalAllCoverTopsSorted_of_noBeatPruned 4
    (by decide : 4 ≤ 11+1) (by decide : (first426Base ++ [11, 13]).length + 4 = 11+1) sorted numeric
  simpa only [first426Test, List.append_assoc, List.cons_append, List.nil_append] using result

#print axioms original426ElevenThen13

end FiniteTopology.R490FloorChecks
