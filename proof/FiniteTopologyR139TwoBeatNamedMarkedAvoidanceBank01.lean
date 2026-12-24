module

public import FiniteTopologyR139TwoBeatNamedAvoidingCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.style.haveILetI false

def markAvoidanceBank01 : List ((Rows × Fin 11) × AvoidingCoreWitness) := [
  (([2032, 1008, 1136, 1920, 0, 0, 0, 0, 0, 0, 0], 9), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([2032, 1008, 1136, 1920, 0, 0, 0, 0, 0, 0, 0], 10), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], 1), ⟨![0, 2, 4, 5, 6, 9], ![0, 0, 1, 0, 2, 3, 4, 2, 2, 5, 2]⟩),
  (([2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], 2), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], 3), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], 4), ⟨![0, 1, 5, 6, 7, 8], ![0, 1, 0, 0, 2, 2, 3, 4, 5, 2, 2]⟩),
  (([2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], 5), ⟨![0, 1, 4, 6, 7, 8], ![0, 1, 0, 0, 2, 2, 3, 4, 5, 2, 2]⟩),
  (([2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], 6), ⟨![0, 1, 4, 5, 7, 8], ![0, 1, 0, 0, 2, 3, 2, 4, 5, 2, 2]⟩),
]

theorem markAvoidanceBank01_checked : markAvoidanceBank01.all (fun r => decide (r.2.Valid r.1.1 r.1.2)) = true := by
  decide +kernel

#print axioms markAvoidanceBank01_checked

end FiniteTopology.R139TwoBeat
