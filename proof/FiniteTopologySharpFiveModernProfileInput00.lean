module

public import FiniteTopologySharpFiveModernProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern.ProfileInput00

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def indices : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem checked : auditEntries archive00 indices = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.SharpFiveModern.ProfileInput00
