module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank04 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 1776, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 2032, 2032, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 2032, 1136, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 10], ![0, 1, 2, 0, 3, 4, 5, 3, 3, 3, 6]⟩),
  ([2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 10], ![0, 1, 2, 0, 3, 4, 5, 3, 3, 3, 6]⟩),
  ([2032, 2032, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 9], ![0, 1, 2, 0, 3, 4, 5, 3, 3, 6, 3]⟩),
  ([1520, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 10], ![0, 1, 2, 0, 3, 4, 5, 3, 3, 3, 6]⟩),
  ([2032, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 9], ![0, 1, 2, 0, 3, 4, 5, 3, 3, 6, 3]⟩),
]

theorem sharedCoreBank04_checked : sharedCoreBank04.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank04_checked

end FiniteTopology.R139TwoBeat
