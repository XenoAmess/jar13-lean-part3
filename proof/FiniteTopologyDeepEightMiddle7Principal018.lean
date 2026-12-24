module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal018Data
public import FiniteTopologyDeepEightMiddle7Principal018LowerPart000
public import FiniteTopologyDeepEightMiddle7Principal018LowerPart001
public import FiniteTopologyDeepEightMiddle7Principal018LowerPart002
public import FiniteTopologyDeepEightMiddle7Principal018LowerPart003
public import FiniteTopologyDeepEightMiddle7Principal018LowerPart004

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal018

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle7Principal018Data.group

def lowerInputs : List DownUpDescriptor := Middle7Principal018LowerPart000.items ++ Middle7Principal018LowerPart001.items ++ Middle7Principal018LowerPart002.items ++ Middle7Principal018LowerPart003.items ++ Middle7Principal018LowerPart004.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle7Principal018Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle7Principal018LowerPart000.checked, Middle7Principal018LowerPart001.checked, Middle7Principal018LowerPart002.checked, Middle7Principal018LowerPart003.checked, Middle7Principal018LowerPart004.checked, List.all_append, Bool.and_self]

theorem upperChecked : group.checkUpper = true := by decide +kernel

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal018
