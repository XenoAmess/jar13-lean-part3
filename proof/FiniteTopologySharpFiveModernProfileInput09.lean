module

public import FiniteTopologySharpFiveModernProfileInputs

@[expose] public section

namespace FiniteTopology.SharpFiveModern.ProfileInput09

set_option maxHeartbeats 0
set_option maxRecDepth 18000

def indices : List Nat :=
  [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]

theorem checked : auditEntries archive09 indices = true := by
  decide +kernel

#print axioms checked

end FiniteTopology.SharpFiveModern.ProfileInput09
