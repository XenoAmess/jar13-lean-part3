module

public import FiniteTopologySharpFiveModernProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern.ProfileInput10

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def indices : List Nat :=
  [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]

theorem checked : auditEntries archive10 indices = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.SharpFiveModern.ProfileInput10
