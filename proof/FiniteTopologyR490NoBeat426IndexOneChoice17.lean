module

public import FiniteTopologyR490NoBeat426IndexOneGeometry
public import FiniteTopologyR490CoverGateFeasibilityPruning

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426IndexOneChoiceAddress17 :
    archive426IndexOneChoices[17]? = some (55, 48) := by
  decide +kernel

theorem archive426IndexOneChoice17 :
    allCoverTopsSorted (original426Base 1).length (archive426IndexOneChoices.drop 17) 5
      (archive426IndexOneState.add 48) (fun rest => archive426IndexOneTest (55 :: rest)) = true := by
  have numeric :
      noBeatFeasibilityPruned (original426Base 1).length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        5 (original426Base 1 ++ [55]) (archive426IndexOneChoices.drop 17) (archive426IndexOneState.add 48) = true := by
    decide +kernel
  have sorted : (archive426IndexOneChoices.drop 17).Pairwise (fun x y => x.1 < y.1) := by
    decide +kernel
  have result := originalAllCoverTopsSorted_of_feasibilityPruned 5
    (by decide : 4 ≤ 11+1) (by decide : (original426Base 1 ++ [55]).length + 5 = 11+1) sorted numeric
  simpa only [archive426IndexOneTest, List.append_assoc, List.singleton_append] using result

#print axioms archive426IndexOneChoiceAddress17
#print axioms archive426IndexOneChoice17

end FiniteTopology.R490FloorChecks
