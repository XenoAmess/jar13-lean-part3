module

public import FiniteTopologySharpRise336Roster01
public import FiniteTopologySharpFiveBind336OrdinaryG01P000
public import FiniteTopologySharpFiveBind336OrdinaryG01P001
public import FiniteTopologySharpFiveBind336OrdinaryG01P002
public import FiniteTopologySharpFiveBind336OrdinaryG01P003
public import FiniteTopologySharpFiveBind336OrdinaryG01P004
public import FiniteTopologySharpFiveBind336OrdinaryG01P005
public import FiniteTopologySharpFiveBind336OrdinaryG01P006
public import FiniteTopologySharpFiveBind336OrdinaryG01P007
public import FiniteTopologySharpFiveBind336OrdinaryG01P008
public import FiniteTopologySharpFiveBind336OrdinaryG01P009
public import FiniteTopologySharpFiveBind336OrdinaryG01P010
public import FiniteTopologySharpFiveBind336OrdinaryG01P011
public import FiniteTopologySharpFiveBind336OrdinaryG01P012
public import FiniteTopologySharpFiveBind336OrdinaryG01P013

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group01

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000 ++ (packagePending001 ++ (packagePending002 ++ (packagePending003 ++ (packagePending004 ++ (packagePending005 ++ (packagePending006 ++ (packagePending007 ++ (packagePending008 ++ (packagePending009 ++ (packagePending010 ++ (packagePending011 ++ (packagePending012 ++ (packagePending013)))))))))))))

theorem covered : CoveredArray Shape336Light.roster01 remaining := by
  intro r present
  have aligned : Shape336Light.roster01.toList = packageKeys000 ++ (packageKeys001 ++ (packageKeys002 ++ (packageKeys003 ++ (packageKeys004 ++ (packageKeys005 ++ (packageKeys006 ++ (packageKeys007 ++ (packageKeys008 ++ (packageKeys009 ++ (packageKeys010 ++ (packageKeys011 ++ (packageKeys012 ++ (packageKeys013))))))))))))) := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact (coveredListAppend packageCovered000 (coveredListAppend packageCovered001 (coveredListAppend packageCovered002 (coveredListAppend packageCovered003 (coveredListAppend packageCovered004 (coveredListAppend packageCovered005 (coveredListAppend packageCovered006 (coveredListAppend packageCovered007 (coveredListAppend packageCovered008 (coveredListAppend packageCovered009 (coveredListAppend packageCovered010 (coveredListAppend packageCovered011 (coveredListAppend packageCovered012 packageCovered013))))))))))))) listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group01
