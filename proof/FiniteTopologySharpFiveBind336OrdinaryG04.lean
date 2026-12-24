module

public import FiniteTopologySharpRise336Roster04
public import FiniteTopologySharpFiveBind336OrdinaryG04P000
public import FiniteTopologySharpFiveBind336OrdinaryG04P001
public import FiniteTopologySharpFiveBind336OrdinaryG04P002
public import FiniteTopologySharpFiveBind336OrdinaryG04P003
public import FiniteTopologySharpFiveBind336OrdinaryG04P004
public import FiniteTopologySharpFiveBind336OrdinaryG04P005
public import FiniteTopologySharpFiveBind336OrdinaryG04P006
public import FiniteTopologySharpFiveBind336OrdinaryG04P007
public import FiniteTopologySharpFiveBind336OrdinaryG04P008
public import FiniteTopologySharpFiveBind336OrdinaryG04P009
public import FiniteTopologySharpFiveBind336OrdinaryG04P010
public import FiniteTopologySharpFiveBind336OrdinaryG04P011
public import FiniteTopologySharpFiveBind336OrdinaryG04P012
public import FiniteTopologySharpFiveBind336OrdinaryG04P013
public import FiniteTopologySharpFiveBind336OrdinaryG04P014
public import FiniteTopologySharpFiveBind336OrdinaryG04P015
public import FiniteTopologySharpFiveBind336OrdinaryG04P016
public import FiniteTopologySharpFiveBind336OrdinaryG04P017
public import FiniteTopologySharpFiveBind336OrdinaryG04P018
public import FiniteTopologySharpFiveBind336OrdinaryG04P019
public import FiniteTopologySharpFiveBind336OrdinaryG04P020

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group04

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def remaining : List Rows := packagePending000 ++ (packagePending001 ++ (packagePending002 ++ (packagePending003 ++ (packagePending004 ++ (packagePending005 ++ (packagePending006 ++ (packagePending007 ++ (packagePending008 ++ (packagePending009 ++ (packagePending010 ++ (packagePending011 ++ (packagePending012 ++ (packagePending013 ++ (packagePending014 ++ (packagePending015 ++ (packagePending016 ++ (packagePending017 ++ (packagePending018 ++ (packagePending019 ++ (packagePending020))))))))))))))))))))

theorem covered : CoveredArray Shape336Light.roster04 remaining := by
  intro r present
  have aligned : Shape336Light.roster04.toList = packageKeys000 ++ (packageKeys001 ++ (packageKeys002 ++ (packageKeys003 ++ (packageKeys004 ++ (packageKeys005 ++ (packageKeys006 ++ (packageKeys007 ++ (packageKeys008 ++ (packageKeys009 ++ (packageKeys010 ++ (packageKeys011 ++ (packageKeys012 ++ (packageKeys013 ++ (packageKeys014 ++ (packageKeys015 ++ (packageKeys016 ++ (packageKeys017 ++ (packageKeys018 ++ (packageKeys019 ++ (packageKeys020)))))))))))))))))))) := rfl
  have listed := Array.mem_toList_iff.mpr present
  rw [aligned] at listed
  exact (coveredListAppend packageCovered000 (coveredListAppend packageCovered001 (coveredListAppend packageCovered002 (coveredListAppend packageCovered003 (coveredListAppend packageCovered004 (coveredListAppend packageCovered005 (coveredListAppend packageCovered006 (coveredListAppend packageCovered007 (coveredListAppend packageCovered008 (coveredListAppend packageCovered009 (coveredListAppend packageCovered010 (coveredListAppend packageCovered011 (coveredListAppend packageCovered012 (coveredListAppend packageCovered013 (coveredListAppend packageCovered014 (coveredListAppend packageCovered015 (coveredListAppend packageCovered016 (coveredListAppend packageCovered017 (coveredListAppend packageCovered018 (coveredListAppend packageCovered019 packageCovered020)))))))))))))))))))) listed

#print axioms covered

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group04
