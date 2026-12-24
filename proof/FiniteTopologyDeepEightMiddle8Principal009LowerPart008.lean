module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal009Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal009LowerPart008

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 896⟩, ⟨2048, 900⟩, ⟨2048, 904⟩, ⟨2048, 908⟩, ⟨2048, 912⟩, ⟨2048, 916⟩, ⟨2048, 920⟩, ⟨2048, 924⟩, ⟨2048, 928⟩, ⟨2048, 932⟩, ⟨2048, 936⟩, ⟨2048, 940⟩, ⟨2048, 944⟩, ⟨2048, 948⟩, ⟨2048, 952⟩, ⟨2048, 956⟩, ⟨2048, 960⟩, ⟨2048, 964⟩, ⟨2048, 968⟩, ⟨2048, 972⟩, ⟨2048, 976⟩, ⟨2048, 980⟩, ⟨2048, 984⟩, ⟨2048, 988⟩, ⟨2048, 992⟩, ⟨2048, 996⟩, ⟨2048, 1000⟩, ⟨2048, 1004⟩]

theorem checked : items.all Middle8Principal009Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal009LowerPart008
