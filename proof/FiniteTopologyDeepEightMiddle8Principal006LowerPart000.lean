module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal006Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal006LowerPart000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 0⟩, ⟨2048, 4⟩, ⟨2048, 8⟩, ⟨2048, 12⟩, ⟨2048, 16⟩, ⟨2048, 20⟩, ⟨2048, 24⟩, ⟨2048, 28⟩, ⟨2048, 32⟩, ⟨2048, 36⟩, ⟨2048, 40⟩, ⟨2048, 44⟩, ⟨2048, 48⟩, ⟨2048, 52⟩, ⟨2048, 56⟩, ⟨2048, 60⟩, ⟨2048, 64⟩, ⟨2048, 68⟩, ⟨2048, 72⟩, ⟨2048, 76⟩, ⟨2048, 80⟩, ⟨2048, 84⟩, ⟨2048, 88⟩, ⟨2048, 92⟩, ⟨2048, 96⟩, ⟨2048, 100⟩, ⟨2048, 104⟩, ⟨2048, 108⟩]

theorem checked : items.all Middle8Principal006Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal006LowerPart000
