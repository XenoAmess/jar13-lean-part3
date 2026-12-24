module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal009Data
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart000
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart001
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart002
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart003
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart004
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart005
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart006
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart007
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart008
public import FiniteTopologyDeepEightMiddle8Principal009LowerPart009

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal009

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle8Principal009Data.group

def lowerInputs : List DownUpDescriptor := Middle8Principal009LowerPart000.items ++ Middle8Principal009LowerPart001.items ++ Middle8Principal009LowerPart002.items ++ Middle8Principal009LowerPart003.items ++ Middle8Principal009LowerPart004.items ++ Middle8Principal009LowerPart005.items ++ Middle8Principal009LowerPart006.items ++ Middle8Principal009LowerPart007.items ++ Middle8Principal009LowerPart008.items ++ Middle8Principal009LowerPart009.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle8Principal009Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle8Principal009LowerPart000.checked, Middle8Principal009LowerPart001.checked, Middle8Principal009LowerPart002.checked, Middle8Principal009LowerPart003.checked, Middle8Principal009LowerPart004.checked, Middle8Principal009LowerPart005.checked, Middle8Principal009LowerPart006.checked, Middle8Principal009LowerPart007.checked, Middle8Principal009LowerPart008.checked, Middle8Principal009LowerPart009.checked, List.all_append, Bool.and_self]

theorem upperChecked : group.checkUpper = true := by decide +kernel

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal009
