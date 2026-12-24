module

public import FiniteTopologyR139TwoBeatNamedAvoidingCoreFloor

@[expose] public section

namespace FiniteTopology.R139TwoBeat


set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.style.haveILetI false

def markAvoidanceBank06 : List ((Rows × Fin 11) × AvoidingCoreWitness) := [
  (([2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 8), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 9), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 10), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([1520, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 0), ⟨![1, 2, 4, 5, 9, 10], ![0, 0, 1, 0, 2, 3, 2, 2, 2, 4, 5]⟩),
  (([1520, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 1), ⟨![0, 2, 4, 5, 8, 10], ![0, 0, 1, 0, 2, 3, 2, 2, 4, 2, 5]⟩),
  (([1520, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 2), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([1520, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 3), ⟨![0, 1, 4, 5, 6, 7], ![0, 1, 0, 0, 2, 3, 4, 5, 2, 2, 2]⟩),
  (([1520, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], 4), ⟨![0, 1, 5, 6, 7, 10], ![0, 1, 0, 0, 2, 2, 3, 4, 2, 2, 5]⟩),
]

theorem markAvoidanceBank06_checked : markAvoidanceBank06.all (fun r => decide (r.2.Valid r.1.1 r.1.2)) = true := by
  decide +kernel

#print axioms markAvoidanceBank06_checked

end FiniteTopology.R139TwoBeat
