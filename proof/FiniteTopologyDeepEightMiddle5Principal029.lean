module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal029

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1148], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨true, 11, 12⟩], []⟩,
    [], [(10, 2)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

def lowerPart000 : List DownUpDescriptor := [⟨2048, 0⟩, ⟨2048, 4⟩, ⟨2048, 8⟩, ⟨2048, 12⟩, ⟨2048, 16⟩, ⟨2048, 20⟩, ⟨2048, 24⟩, ⟨2048, 28⟩, ⟨2048, 32⟩, ⟨2048, 36⟩, ⟨2048, 40⟩, ⟨2048, 44⟩, ⟨2048, 48⟩, ⟨2048, 52⟩, ⟨2048, 56⟩, ⟨2048, 60⟩, ⟨2048, 64⟩, ⟨2048, 68⟩, ⟨2048, 72⟩, ⟨2048, 76⟩, ⟨2048, 80⟩, ⟨2048, 84⟩, ⟨2048, 88⟩, ⟨2048, 92⟩, ⟨2048, 96⟩, ⟨2048, 100⟩, ⟨2048, 104⟩, ⟨2048, 108⟩, ⟨2048, 112⟩, ⟨2048, 116⟩, ⟨2048, 120⟩, ⟨2048, 124⟩, ⟨2048, 1024⟩, ⟨2048, 1028⟩, ⟨2048, 1032⟩, ⟨2048, 1036⟩, ⟨2048, 1040⟩, ⟨2048, 1044⟩, ⟨2048, 1048⟩, ⟨2048, 1052⟩, ⟨2048, 1056⟩, ⟨2048, 1060⟩, ⟨2048, 1064⟩, ⟨2048, 1068⟩, ⟨2048, 1072⟩, ⟨2048, 1076⟩, ⟨2048, 1080⟩, ⟨2048, 1084⟩, ⟨2048, 1088⟩, ⟨2048, 1092⟩, ⟨2048, 1096⟩, ⟨2048, 1100⟩, ⟨2048, 1104⟩, ⟨2048, 1108⟩, ⟨2048, 1112⟩, ⟨2048, 1116⟩, ⟨2048, 1120⟩, ⟨2048, 1124⟩, ⟨2048, 1128⟩, ⟨2048, 1132⟩, ⟨2048, 1136⟩, ⟨2048, 1140⟩, ⟨2048, 1144⟩, ⟨2048, 1148⟩]
private theorem lowerPart000_checked : lowerPart000.all check = true := by decide +kernel

def lowerInputs : List DownUpDescriptor := lowerPart000
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all check = true
  rw [← lowerExact]
  simp only [lowerInputs, List.all_append, lowerPart000_checked, Bool.and_self]

def upperPart000 : List DownUpDescriptor := [⟨0, 3196⟩]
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

end FiniteTopology.DeepEightCatalogue.Middle5Principal029
