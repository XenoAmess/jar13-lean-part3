module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank02 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 8, 9], ![0, 1, 2, 0, 3, 3, 4, 3, 5, 6, 3]⟩),
  ([2032, 2032, 2016, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 7, 8, 9], ![0, 1, 2, 0, 3, 3, 3, 4, 5, 6, 3]⟩),
  ([2032, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 2016, 2016, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 496, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 1008, 1520, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
]

theorem sharedCoreBank02_checked : sharedCoreBank02.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank02_checked

end FiniteTopology.R139TwoBeat
