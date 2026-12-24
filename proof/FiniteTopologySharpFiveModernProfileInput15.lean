module

public import FiniteTopologySharpFiveModernProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern.ProfileInput15

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def indices : List Nat :=
  [240, 241, 242, 243, 244, 245]

theorem checked : auditEntries archive15 indices = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.SharpFiveModern.ProfileInput15
