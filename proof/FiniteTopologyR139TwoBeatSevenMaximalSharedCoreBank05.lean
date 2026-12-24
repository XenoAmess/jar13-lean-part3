module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank05 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 8], ![0, 1, 2, 0, 3, 4, 5, 3, 6, 3, 3]⟩),
  ([2032, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 9, 10], ![0, 1, 2, 0, 3, 4, 3, 3, 3, 5, 6]⟩),
  ([2032, 2032, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 8, 9], ![0, 1, 2, 0, 3, 4, 3, 3, 5, 6, 3]⟩),
  ([1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 9, 10], ![0, 1, 2, 0, 3, 4, 3, 3, 3, 5, 6]⟩),
  ([2032, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 8, 9], ![0, 1, 2, 0, 3, 4, 3, 3, 5, 6, 3]⟩),
  ([2032, 2032, 1968, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 7, 8], ![0, 1, 2, 0, 3, 4, 3, 5, 6, 3, 3]⟩),
]

theorem sharedCoreBank05_checked : sharedCoreBank05.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank05_checked

end FiniteTopology.R139TwoBeat
