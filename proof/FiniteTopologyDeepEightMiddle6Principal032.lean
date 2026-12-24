module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal032

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 248, 1276], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨true, 11, 12⟩], [⟨2048, 12, 41, ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 20, 41, ⟨#v[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 36, 41, ⟨#v[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 68, 41, ⟨#v[0, 1, 3, 4, 5, 6, 2, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 132, 41, ⟨#v[0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 11, 12, 10]⟩⟩]⟩,
    [], [(2, 3)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

def lowerPart000 : List DownUpDescriptor := [⟨2048, 0⟩, ⟨2048, 4⟩, ⟨2048, 8⟩, ⟨2048, 12⟩, ⟨2048, 16⟩, ⟨2048, 20⟩, ⟨2048, 24⟩, ⟨2048, 28⟩, ⟨2048, 32⟩, ⟨2048, 36⟩, ⟨2048, 40⟩, ⟨2048, 44⟩, ⟨2048, 48⟩, ⟨2048, 52⟩, ⟨2048, 56⟩, ⟨2048, 60⟩, ⟨2048, 64⟩, ⟨2048, 68⟩, ⟨2048, 72⟩, ⟨2048, 76⟩, ⟨2048, 80⟩, ⟨2048, 84⟩, ⟨2048, 88⟩, ⟨2048, 92⟩, ⟨2048, 96⟩, ⟨2048, 100⟩, ⟨2048, 104⟩, ⟨2048, 108⟩, ⟨2048, 112⟩, ⟨2048, 116⟩, ⟨2048, 120⟩, ⟨2048, 124⟩, ⟨2048, 128⟩, ⟨2048, 132⟩, ⟨2048, 136⟩, ⟨2048, 140⟩, ⟨2048, 144⟩, ⟨2048, 148⟩, ⟨2048, 152⟩, ⟨2048, 156⟩, ⟨2048, 160⟩, ⟨2048, 164⟩, ⟨2048, 168⟩, ⟨2048, 172⟩, ⟨2048, 176⟩, ⟨2048, 180⟩, ⟨2048, 184⟩, ⟨2048, 188⟩, ⟨2048, 192⟩, ⟨2048, 196⟩, ⟨2048, 200⟩, ⟨2048, 204⟩, ⟨2048, 208⟩, ⟨2048, 212⟩, ⟨2048, 216⟩, ⟨2048, 220⟩, ⟨2048, 224⟩, ⟨2048, 228⟩, ⟨2048, 232⟩, ⟨2048, 236⟩, ⟨2048, 240⟩, ⟨2048, 244⟩, ⟨2048, 248⟩, ⟨2048, 252⟩]
private theorem lowerPart000_checked : lowerPart000.all check = true := by decide +kernel

def lowerPart001 : List DownUpDescriptor := [⟨2048, 1272⟩, ⟨2048, 1276⟩]
private theorem lowerPart001_checked : lowerPart001.all check = true := by decide +kernel

def lowerInputs : List DownUpDescriptor := lowerPart000 ++ lowerPart001
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all check = true
  rw [← lowerExact]
  simp only [lowerInputs, List.all_append, lowerPart000_checked, lowerPart001_checked, Bool.and_self]

def upperPart000 : List DownUpDescriptor := [⟨0, 3324⟩]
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

end FiniteTopology.DeepEightCatalogue.Middle6Principal032
