module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart000
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart001
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart002
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart003
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart004
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart005
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart006
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart007
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart008
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart009
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart010
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart011
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart012
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart013
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart014
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart015
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart016
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart017
public import FiniteTopologyDeepEightMiddle8Principal000LowerPart018
public import FiniteTopologyDeepEightMiddle8Principal000UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle8Principal000Data.group

def lowerInputs : List DownUpDescriptor := Middle8Principal000LowerPart000.items ++ Middle8Principal000LowerPart001.items ++ Middle8Principal000LowerPart002.items ++ Middle8Principal000LowerPart003.items ++ Middle8Principal000LowerPart004.items ++ Middle8Principal000LowerPart005.items ++ Middle8Principal000LowerPart006.items ++ Middle8Principal000LowerPart007.items ++ Middle8Principal000LowerPart008.items ++ Middle8Principal000LowerPart009.items ++ Middle8Principal000LowerPart010.items ++ Middle8Principal000LowerPart011.items ++ Middle8Principal000LowerPart012.items ++ Middle8Principal000LowerPart013.items ++ Middle8Principal000LowerPart014.items ++ Middle8Principal000LowerPart015.items ++ Middle8Principal000LowerPart016.items ++ Middle8Principal000LowerPart017.items ++ Middle8Principal000LowerPart018.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle8Principal000Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle8Principal000LowerPart000.checked, Middle8Principal000LowerPart001.checked, Middle8Principal000LowerPart002.checked, Middle8Principal000LowerPart003.checked, Middle8Principal000LowerPart004.checked, Middle8Principal000LowerPart005.checked, Middle8Principal000LowerPart006.checked, Middle8Principal000LowerPart007.checked, Middle8Principal000LowerPart008.checked, Middle8Principal000LowerPart009.checked, Middle8Principal000LowerPart010.checked, Middle8Principal000LowerPart011.checked, Middle8Principal000LowerPart012.checked, Middle8Principal000LowerPart013.checked, Middle8Principal000LowerPart014.checked, Middle8Principal000LowerPart015.checked, Middle8Principal000LowerPart016.checked, Middle8Principal000LowerPart017.checked, Middle8Principal000LowerPart018.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle8Principal000UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle8Principal000Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle8Principal000UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000
