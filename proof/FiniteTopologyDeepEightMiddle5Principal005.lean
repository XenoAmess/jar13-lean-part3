module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal005Data
public import FiniteTopologyDeepEightMiddle5Principal005LowerPart000
public import FiniteTopologyDeepEightMiddle5Principal005LowerPart001
public import FiniteTopologyDeepEightMiddle5Principal005LowerPart002
public import FiniteTopologyDeepEightMiddle5Principal005LowerPart003
public import FiniteTopologyDeepEightMiddle5Principal005LowerPart004
public import FiniteTopologyDeepEightMiddle5Principal005UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal005

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle5Principal005Data.group

def lowerInputs : List DownUpDescriptor := Middle5Principal005LowerPart000.items ++ Middle5Principal005LowerPart001.items ++ Middle5Principal005LowerPart002.items ++ Middle5Principal005LowerPart003.items ++ Middle5Principal005LowerPart004.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle5Principal005Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle5Principal005LowerPart000.checked, Middle5Principal005LowerPart001.checked, Middle5Principal005LowerPart002.checked, Middle5Principal005LowerPart003.checked, Middle5Principal005LowerPart004.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle5Principal005UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle5Principal005Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle5Principal005UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal005
