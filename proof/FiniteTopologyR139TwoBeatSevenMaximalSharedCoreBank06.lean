module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank06 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 8, 9, 10], ![0, 1, 2, 0, 3, 3, 3, 3, 4, 5, 6]⟩),
  ([2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 7, 8, 9], ![0, 1, 2, 0, 3, 3, 3, 4, 5, 6, 3]⟩),
  ([2032, 2032, 2000, 2016, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 4, 5, 6, 7], ![0, 1, 2, 0, 3, 4, 5, 6, 3, 3, 3]⟩),
  ([2040, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 3, 3, 3, 4, 5, 6, 3, 3]⟩),
]

theorem sharedCoreBank06_checked : sharedCoreBank06.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank06_checked

end FiniteTopology.R139TwoBeat
