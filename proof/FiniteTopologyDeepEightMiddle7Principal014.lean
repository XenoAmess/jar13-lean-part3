module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal014Data
public import FiniteTopologyDeepEightMiddle7Principal014LowerPart000
public import FiniteTopologyDeepEightMiddle7Principal014LowerPart001
public import FiniteTopologyDeepEightMiddle7Principal014LowerPart002
public import FiniteTopologyDeepEightMiddle7Principal014LowerPart003
public import FiniteTopologyDeepEightMiddle7Principal014LowerPart004
public import FiniteTopologyDeepEightMiddle7Principal014UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal014

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle7Principal014Data.group

def lowerInputs : List DownUpDescriptor := Middle7Principal014LowerPart000.items ++ Middle7Principal014LowerPart001.items ++ Middle7Principal014LowerPart002.items ++ Middle7Principal014LowerPart003.items ++ Middle7Principal014LowerPart004.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle7Principal014Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle7Principal014LowerPart000.checked, Middle7Principal014LowerPart001.checked, Middle7Principal014LowerPart002.checked, Middle7Principal014LowerPart003.checked, Middle7Principal014LowerPart004.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle7Principal014UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle7Principal014Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle7Principal014UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal014
