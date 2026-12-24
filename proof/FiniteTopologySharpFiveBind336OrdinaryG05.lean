module

public import FiniteTopologySharpRise336Roster05
public import FiniteTopologySharpFiveBind336OrdinaryG05P000
public import FiniteTopologySharpFiveBind336OrdinaryG05P001
public import FiniteTopologySharpFiveBind336OrdinaryG05P002
public import FiniteTopologySharpFiveBind336OrdinaryG05P003
public import FiniteTopologySharpFiveBind336OrdinaryG05P004
public import FiniteTopologySharpFiveBind336OrdinaryG05P005
public import FiniteTopologySharpFiveBind336OrdinaryG05P006

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group05

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000 ++ (packagePending001 ++ (packagePending002 ++ (packagePending003 ++ (packagePending004 ++ (packagePending005 ++ (packagePending006))))))

theorem covered : CoveredArray Shape336Light.roster05 remaining := by
  intro r present
  have aligned : Shape336Light.roster05.toList = packageKeys000 ++ (packageKeys001 ++ (packageKeys002 ++ (packageKeys003 ++ (packageKeys004 ++ (packageKeys005 ++ (packageKeys006)))))) := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact (coveredListAppend packageCovered000 (coveredListAppend packageCovered001 (coveredListAppend packageCovered002 (coveredListAppend packageCovered003 (coveredListAppend packageCovered004 (coveredListAppend packageCovered005 packageCovered006)))))) listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group05
