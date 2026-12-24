module

public import FiniteTopologyR490NoBeat426IndexOneLiteralGeometry
public import FiniteTopologyR490CoverGateFeasibilityPruning

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426IndexOneFirst5Second10 :
    allCoverTopsSorted (original426Base 1).length (archive426IndexOneChoices.drop 10) 4
      ((archive426IndexOneState.add 10).add 15) (fun rest => archive426IndexOneTest (10 :: 15 :: rest)) = true := by
  have numeric :
      noBeatFeasibilityPruned (original426Base 1).length 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        4 (original426Base 1 ++ [10, 15]) (archive426IndexOneChoices.drop 10) ((archive426IndexOneState.add 10).add 15) = true := by
    rw [archive426IndexOneBase, archive426IndexOneChoices_eq, archive426IndexOneState_eq]
    decide +kernel
  have sorted : (archive426IndexOneChoices.drop 10).Pairwise (fun p q => p.1 < q.1) := by
    rw [archive426IndexOneChoices_eq]
    decide +kernel
  have result := originalAllCoverTopsSorted_of_feasibilityPruned 4 (by decide : 4 ≤ 11+1)
    (by decide : (original426Base 1 ++ ([10, 15] : List Nat)).length + 4 = 11+1)
    sorted numeric
  simpa only [archive426IndexOneTest, List.append_assoc, List.cons_append, List.nil_append]
    using result

#print axioms archive426IndexOneFirst5Second10

end FiniteTopology.R490FloorChecks
