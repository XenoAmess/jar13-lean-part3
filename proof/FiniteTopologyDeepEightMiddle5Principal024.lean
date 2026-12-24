module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal024Data
public import FiniteTopologyDeepEightMiddle5Principal024LowerPart000
public import FiniteTopologyDeepEightMiddle5Principal024LowerPart001
public import FiniteTopologyDeepEightMiddle5Principal024LowerPart002
public import FiniteTopologyDeepEightMiddle5Principal024LowerPart003
public import FiniteTopologyDeepEightMiddle5Principal024LowerPart004
public import FiniteTopologyDeepEightMiddle5Principal024UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal024

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle5Principal024Data.group

def lowerInputs : List DownUpDescriptor := Middle5Principal024LowerPart000.items ++ Middle5Principal024LowerPart001.items ++ Middle5Principal024LowerPart002.items ++ Middle5Principal024LowerPart003.items ++ Middle5Principal024LowerPart004.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle5Principal024Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle5Principal024LowerPart000.checked, Middle5Principal024LowerPart001.checked, Middle5Principal024LowerPart002.checked, Middle5Principal024LowerPart003.checked, Middle5Principal024LowerPart004.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle5Principal024UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle5Principal024Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle5Principal024UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal024
