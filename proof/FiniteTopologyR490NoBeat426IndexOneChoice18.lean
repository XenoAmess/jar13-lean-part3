module

public import FiniteTopologyR490NoBeat426IndexOneGeometry

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426IndexOneChoiceAddress18 :
    archive426IndexOneChoices[18]? = some (63, 56) := by
  decide +kernel

theorem archive426IndexOneChoice18 :
    allCoverTopsSorted (original426Base 1).length (archive426IndexOneChoices.drop 18) 5
      (archive426IndexOneState.add 56) (fun rest => archive426IndexOneTest (63 :: rest)) = true := by
  have numeric :
      noBeatPruned (original426Base 1).length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        5 (original426Base 1 ++ [63]) (archive426IndexOneChoices.drop 18) (archive426IndexOneState.add 56) = true := by
    decide +kernel
  have sorted : (archive426IndexOneChoices.drop 18).Pairwise (fun x y => x.1 < y.1) := by
    decide +kernel
  have result := originalAllCoverTopsSorted_of_noBeatPruned 5
    (by decide : 4 ≤ 11+1) (by decide : (original426Base 1 ++ [63]).length + 5 = 11+1) sorted numeric
  simpa only [archive426IndexOneTest, List.append_assoc, List.singleton_append] using result

#print axioms archive426IndexOneChoiceAddress18
#print axioms archive426IndexOneChoice18

end FiniteTopology.R490FloorChecks
