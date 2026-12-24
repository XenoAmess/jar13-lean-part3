module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal030Data
public import FiniteTopologyDeepEightMiddle6Principal030LowerPart000
public import FiniteTopologyDeepEightMiddle6Principal030LowerPart001
public import FiniteTopologyDeepEightMiddle6Principal030UpperPart000

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal030

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup := Middle6Principal030Data.group

def lowerInputs : List DownUpDescriptor := Middle6Principal030LowerPart000.items ++ Middle6Principal030LowerPart001.items
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all Middle6Principal030Data.check = true
  rw [← lowerExact]
  simp only [lowerInputs, Middle6Principal030LowerPart000.checked, Middle6Principal030LowerPart001.checked, List.all_append, Bool.and_self]

def upperInputs : List DownUpDescriptor := Middle6Principal030UpperPart000.items
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all Middle6Principal030Data.check = true
  rw [← upperExact]
  simp only [upperInputs, Middle6Principal030UpperPart000.checked]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal030
