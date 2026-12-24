module

public import FiniteTopologySharpRise336Roster07
public import FiniteTopologySharpFiveBind336OrdinaryG07P000

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group07

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000

theorem covered : CoveredArray Shape336Light.roster07 remaining := by
  intro r present
  have aligned : Shape336Light.roster07.toList = packageKeys000 := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact packageCovered000 listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group07
