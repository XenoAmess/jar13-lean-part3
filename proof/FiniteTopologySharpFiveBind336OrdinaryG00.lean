module

public import FiniteTopologySharpRise336Roster00
public import FiniteTopologySharpFiveBind336OrdinaryG00P000
public import FiniteTopologySharpFiveBind336OrdinaryG00P001
public import FiniteTopologySharpFiveBind336OrdinaryG00P002
public import FiniteTopologySharpFiveBind336OrdinaryG00P003

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group00

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000 ++ (packagePending001 ++ (packagePending002 ++ (packagePending003)))

theorem covered : CoveredArray Shape336Light.roster00 remaining := by
  intro r present
  have aligned : Shape336Light.roster00.toList = packageKeys000 ++ (packageKeys001 ++ (packageKeys002 ++ (packageKeys003))) := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact (coveredListAppend packageCovered000 (coveredListAppend packageCovered001 (coveredListAppend packageCovered002 packageCovered003))) listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group00
