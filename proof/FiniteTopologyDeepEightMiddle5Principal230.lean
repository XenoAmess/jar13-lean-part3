module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal230

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[3064, 4088, 3192, 0, 0, 0, 0, 0, 0, 0, 2048, 0], [⟨false, 10, 12⟩, ⟨false, 11, 12⟩, ⟨true, 12, 0⟩, ⟨true, 12, 1⟩, ⟨true, 12, 2⟩], [⟨3, 2048, 54, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨5, 2048, 50, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩]⟩,
    [], [], [(0, 1)]⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

def lowerPart000 : List DownUpDescriptor := [⟨3079, 0⟩]
private theorem lowerPart000_checked : lowerPart000.all check = true := by decide +kernel

def lowerInputs : List DownUpDescriptor := lowerPart000
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all check = true
  rw [← lowerExact]
  simp only [lowerInputs, List.all_append, lowerPart000_checked, Bool.and_self]

def upperPart000 : List DownUpDescriptor := [⟨0, 2048⟩, ⟨1, 2048⟩, ⟨2, 2048⟩, ⟨3, 2048⟩, ⟨4, 2048⟩, ⟨5, 2048⟩, ⟨6, 2048⟩, ⟨7, 2048⟩, ⟨1030, 2048⟩, ⟨1031, 2048⟩]
private theorem upperPart000_checked : upperPart000.all check = true := by decide +kernel

def upperInputs : List DownUpDescriptor := upperPart000
private theorem upperExact :
    upperInputs = principalUpperDescriptors group.source.original.base 11 := by decide +kernel

theorem upperChecked : group.checkUpper = true := by
  change (principalUpperDescriptors group.source.original.base 11).all check = true
  rw [← upperExact]
  simp only [upperInputs, List.all_append, upperPart000_checked, Bool.and_self]

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal230
