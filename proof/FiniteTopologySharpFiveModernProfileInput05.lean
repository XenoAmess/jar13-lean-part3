module

public import FiniteTopologySharpFiveModernProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern.ProfileInput05

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def indices : List Nat :=
  [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

theorem checked : auditEntries archive05 indices = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.SharpFiveModern.ProfileInput05
