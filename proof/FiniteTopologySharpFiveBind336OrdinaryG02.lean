module

public import FiniteTopologySharpRise336Roster02
public import FiniteTopologySharpFiveBind336OrdinaryG02P000
public import FiniteTopologySharpFiveBind336OrdinaryG02P001
public import FiniteTopologySharpFiveBind336OrdinaryG02P002
public import FiniteTopologySharpFiveBind336OrdinaryG02P003
public import FiniteTopologySharpFiveBind336OrdinaryG02P004

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group02

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000 ++ (packagePending001 ++ (packagePending002 ++ (packagePending003 ++ (packagePending004))))

theorem covered : CoveredArray Shape336Light.roster02 remaining := by
  intro r present
  have aligned : Shape336Light.roster02.toList = packageKeys000 ++ (packageKeys001 ++ (packageKeys002 ++ (packageKeys003 ++ (packageKeys004)))) := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact (coveredListAppend packageCovered000 (coveredListAppend packageCovered001 (coveredListAppend packageCovered002 (coveredListAppend packageCovered003 packageCovered004)))) listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group02
