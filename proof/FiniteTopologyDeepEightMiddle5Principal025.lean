module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal025Data
public import FiniteTopologyDeepEightMiddle5Principal025LowerPart000
public import FiniteTopologyDeepEightMiddle5Principal025LowerPart001
public import FiniteTopologyDeepEightMiddle5Principal025LowerPart002
public import FiniteTopologyDeepEightMiddle5Principal025LowerPart003
public import FiniteTopologyDeepEightMiddle5Principal025LowerPart004
public import FiniteTopologyDeepEightMiddle5Principal025UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal025

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle5Principal025Data.group

def lowerInputs : List DownUpDescriptor := Middle5Principal025LowerPart000.items ++ Middle5Principal025LowerPart001.items ++ Middle5Principal025LowerPart002.items ++ Middle5Principal025LowerPart003.items ++ Middle5Principal025LowerPart004.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle5Principal025Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle5Principal025LowerPart000.checked, Middle5Principal025LowerPart001.checked, Middle5Principal025LowerPart002.checked, Middle5Principal025LowerPart003.checked, Middle5Principal025LowerPart004.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle5Principal025UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle5Principal025Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle5Principal025UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal025
