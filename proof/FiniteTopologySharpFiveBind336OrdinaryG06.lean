module

public import FiniteTopologySharpRise336Roster06
public import FiniteTopologySharpFiveBind336OrdinaryG06P000
public import FiniteTopologySharpFiveBind336OrdinaryG06P001

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group06

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000 ++ (packagePending001)

theorem covered : CoveredArray Shape336Light.roster06 remaining := by
  intro r present
  have aligned : Shape336Light.roster06.toList = packageKeys000 ++ (packageKeys001) := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact (coveredListAppend packageCovered000 packageCovered001) listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group06
