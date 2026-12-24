module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal003Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal003LowerPart007

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 784⟩, ⟨2048, 788⟩, ⟨2048, 792⟩, ⟨2048, 796⟩, ⟨2048, 800⟩, ⟨2048, 804⟩, ⟨2048, 808⟩, ⟨2048, 812⟩, ⟨2048, 816⟩, ⟨2048, 820⟩, ⟨2048, 824⟩, ⟨2048, 828⟩, ⟨2048, 832⟩, ⟨2048, 836⟩, ⟨2048, 840⟩, ⟨2048, 844⟩, ⟨2048, 848⟩, ⟨2048, 852⟩, ⟨2048, 856⟩, ⟨2048, 860⟩, ⟨2048, 864⟩, ⟨2048, 868⟩, ⟨2048, 872⟩, ⟨2048, 876⟩, ⟨2048, 880⟩, ⟨2048, 884⟩, ⟨2048, 888⟩, ⟨2048, 892⟩]

theorem checked : items.all Middle8Principal003Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal003LowerPart007
