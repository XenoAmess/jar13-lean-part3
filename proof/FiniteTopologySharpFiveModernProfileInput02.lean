module

public import FiniteTopologySharpFiveModernProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern.ProfileInput02

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def indices : List Nat :=
  [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem checked : auditEntries archive02 indices = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.SharpFiveModern.ProfileInput02
