module

public import FiniteTopologyR139TwoBeatSharedCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sharedCoreBank01 : List (Rows × SharedCoreWitness 4) := [
  ([2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 6, 7, 8, 9], ![0, 1, 2, 0, 3, 3, 3, 4, 5, 6, 3]⟩),
  ([2032, 2032, 1504, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 2016, 1536, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 1248, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 10], ![0, 1, 2, 0, 3, 3, 4, 5, 3, 3, 6]⟩),
  ([2032, 2032, 1760, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 9], ![0, 1, 2, 0, 3, 3, 4, 5, 3, 6, 3]⟩),
  ([2032, 2032, 2016, 1792, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 7, 8], ![0, 1, 2, 0, 3, 3, 4, 5, 6, 3, 3]⟩),
  ([2032, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0], ⟨![0, 1, 2, 5, 6, 9, 10], ![0, 1, 2, 0, 3, 3, 4, 3, 3, 5, 6]⟩),
]

theorem sharedCoreBank01_checked : sharedCoreBank01.all (fun item => decide (item.2.Valid item.1)) = true := by
  decide +kernel

#print axioms sharedCoreBank01_checked

end FiniteTopology.R139TwoBeat
