module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank07 : List (Rows × SharedCoreWitness 4) := [
  ([2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 3, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2040, 2040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 3, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2040, 2040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 3, 3, 4, 5, 6, 3, 3, 3]⟩),
]

theorem sharedCoreBank07_checked : sharedCoreBank07.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank07_checked

end FiniteTopology.R139TwoBeat
