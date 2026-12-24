module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal013Data
public import FiniteTopologyDeepEightMiddle6Principal013LowerPart000
public import FiniteTopologyDeepEightMiddle6Principal013LowerPart001
public import FiniteTopologyDeepEightMiddle6Principal013LowerPart002
public import FiniteTopologyDeepEightMiddle6Principal013LowerPart003
public import FiniteTopologyDeepEightMiddle6Principal013LowerPart004
public import FiniteTopologyDeepEightMiddle6Principal013UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal013

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle6Principal013Data.group

def lowerInputs : List DownUpDescriptor := Middle6Principal013LowerPart000.items ++ Middle6Principal013LowerPart001.items ++ Middle6Principal013LowerPart002.items ++ Middle6Principal013LowerPart003.items ++ Middle6Principal013LowerPart004.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle6Principal013Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle6Principal013LowerPart000.checked, Middle6Principal013LowerPart001.checked, Middle6Principal013LowerPart002.checked, Middle6Principal013LowerPart003.checked, Middle6Principal013LowerPart004.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle6Principal013UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle6Principal013Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle6Principal013UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal013
