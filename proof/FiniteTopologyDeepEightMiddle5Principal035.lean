module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal035

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 124, 1148], [⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 11, 12⟩, ⟨false, 11, 10⟩], []⟩,
    [⟨false, 11, 10⟩], [(12, 2)], []⟩,
    none, some ⟨false, 11, 10⟩⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

def lowerPart000 : List DownUpDescriptor := [⟨2048, 0⟩, ⟨2048, 4⟩, ⟨2048, 8⟩, ⟨2048, 12⟩, ⟨2048, 16⟩, ⟨2048, 20⟩, ⟨2048, 24⟩, ⟨2048, 28⟩, ⟨2048, 32⟩, ⟨2048, 36⟩, ⟨2048, 40⟩, ⟨2048, 44⟩, ⟨2048, 48⟩, ⟨2048, 52⟩, ⟨2048, 56⟩, ⟨2048, 60⟩, ⟨2048, 64⟩, ⟨2048, 68⟩, ⟨2048, 72⟩, ⟨2048, 76⟩, ⟨2048, 80⟩, ⟨2048, 84⟩, ⟨2048, 88⟩, ⟨2048, 92⟩, ⟨2048, 96⟩, ⟨2048, 100⟩, ⟨2048, 104⟩, ⟨2048, 108⟩, ⟨2048, 112⟩, ⟨2048, 116⟩, ⟨2048, 120⟩, ⟨2048, 124⟩, ⟨2048, 1148⟩]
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

end FiniteTopology.DeepEightCatalogue.Middle5Principal035
