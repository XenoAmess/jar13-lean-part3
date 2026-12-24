module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal075

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[2040, 4088, 1016, 0, 0, 0, 0, 0, 0, 0, 0, 1536], [⟨true, 11, 1⟩, ⟨true, 11, 12⟩], []⟩,
    [⟨true, 11, 1⟩], [(9, 10)], [(1, 12)]⟩,
    some ⟨true, 11, 1⟩, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

theorem lowerChecked : group.checkLower = true := by decide +kernel

def upperPart000 : List DownUpDescriptor := [⟨0, 3584⟩, ⟨2, 3584⟩]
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

end FiniteTopology.DeepEightCatalogue.Middle7Principal075
