module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank03 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 2032, 2032, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 2032, 240, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 1008, 1264, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 2032, 1264, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([1008, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
]

theorem sharedCoreBank03_checked : sharedCoreBank03.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank03_checked

end FiniteTopology.R139TwoBeat
