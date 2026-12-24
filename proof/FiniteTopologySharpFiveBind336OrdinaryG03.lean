module

public import FiniteTopologySharpRise336Roster03
public import FiniteTopologySharpFiveBind336OrdinaryG03P000

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group03

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000

theorem covered : CoveredArray Shape336Light.roster03 remaining := by
  intro r present
  have aligned : Shape336Light.roster03.toList = packageKeys000 := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact packageCovered000 listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group03
