module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal053

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[4088, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1024], [⟨false, 11, 10⟩, ⟨false, 11, 12⟩], []⟩,
    [⟨false, 11, 10⟩], [(10, 12)], [(0, 1)]⟩,
    none, some ⟨false, 11, 10⟩⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

def lowerPart000 : List DownUpDescriptor := [⟨2055, 0⟩, ⟨2055, 1024⟩]
private theorem lowerPart000_checked : lowerPart000.all check = true := by decide +kernel

def lowerInputs : List DownUpDescriptor := lowerPart000
private theorem lowerExact :
    lowerInputs = principalLowerDescriptors group.source.original.base 11 := by decide +kernel

theorem lowerChecked : group.checkLower = true := by
  change (principalLowerDescriptors group.source.original.base 11).all check = true
  rw [← lowerExact]
  simp only [lowerInputs, List.all_append, lowerPart000_checked, Bool.and_self]

theorem upperChecked : group.checkUpper = true := by decide +kernel

theorem checked : group.check = true :=
  Bool.and_eq_true_iff.mpr ⟨lowerChecked, upperChecked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal053
