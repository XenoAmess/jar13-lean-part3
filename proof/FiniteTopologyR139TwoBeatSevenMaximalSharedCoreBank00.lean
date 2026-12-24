module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank00 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 1920, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 7, 8, 9, 10], ![0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6]⟩),
  ([2032, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 7, 8, 9, 10], ![0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6]⟩),
  ([2032, 2032, 1984, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 6, 7, 8, 9], ![0, 1, 2, 0, 3, 3, 3, 4, 5, 6, 3]⟩),
  ([2032, 2032, 1728, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 6, 7, 9, 10], ![0, 1, 2, 0, 3, 3, 3, 4, 3, 5, 6]⟩),
  ([2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 6, 7, 8, 9], ![0, 1, 2, 0, 3, 3, 3, 4, 5, 6, 3]⟩),
  ([2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 6, 8, 9, 10], ![0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6]⟩),
  ([2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 6, 7, 8, 9], ![0, 1, 2, 0, 3, 3, 3, 4, 5, 6, 3]⟩),
]

theorem sharedCoreBank00_checked : sharedCoreBank00.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank00_checked

end FiniteTopology.R139TwoBeat
