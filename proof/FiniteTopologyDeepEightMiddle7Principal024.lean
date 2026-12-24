module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal024Data
public import FiniteTopologyDeepEightMiddle7Principal024LowerPart000
public import FiniteTopologyDeepEightMiddle7Principal024LowerPart001
public import FiniteTopologyDeepEightMiddle7Principal024LowerPart002
public import FiniteTopologyDeepEightMiddle7Principal024UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal024

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle7Principal024Data.group

def lowerInputs : List DownUpDescriptor := Middle7Principal024LowerPart000.items ++ Middle7Principal024LowerPart001.items ++ Middle7Principal024LowerPart002.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle7Principal024Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle7Principal024LowerPart000.checked, Middle7Principal024LowerPart001.checked, Middle7Principal024LowerPart002.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle7Principal024UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle7Principal024Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle7Principal024UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal024
