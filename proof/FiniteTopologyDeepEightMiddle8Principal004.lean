module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal004Data
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart000
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart001
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart002
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart003
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart004
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart005
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart006
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart007
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart008
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart009
public import FiniteTopologyDeepEightMiddle8Principal004LowerPart010
public import FiniteTopologyDeepEightMiddle8Principal004UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle8Principal004Data.group

def lowerInputs : List DownUpDescriptor := Middle8Principal004LowerPart000.items ++ Middle8Principal004LowerPart001.items ++ Middle8Principal004LowerPart002.items ++ Middle8Principal004LowerPart003.items ++ Middle8Principal004LowerPart004.items ++ Middle8Principal004LowerPart005.items ++ Middle8Principal004LowerPart006.items ++ Middle8Principal004LowerPart007.items ++ Middle8Principal004LowerPart008.items ++ Middle8Principal004LowerPart009.items ++ Middle8Principal004LowerPart010.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle8Principal004Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle8Principal004LowerPart000.checked, Middle8Principal004LowerPart001.checked, Middle8Principal004LowerPart002.checked, Middle8Principal004LowerPart003.checked, Middle8Principal004LowerPart004.checked, Middle8Principal004LowerPart005.checked, Middle8Principal004LowerPart006.checked, Middle8Principal004LowerPart007.checked, Middle8Principal004LowerPart008.checked, Middle8Principal004LowerPart009.checked, Middle8Principal004LowerPart010.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle8Principal004UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle8Principal004Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle8Principal004UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal004
