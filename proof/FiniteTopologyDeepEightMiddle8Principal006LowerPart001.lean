module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal006Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal006LowerPart001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 112⟩, ⟨2048, 116⟩, ⟨2048, 120⟩, ⟨2048, 124⟩, ⟨2048, 128⟩, ⟨2048, 132⟩, ⟨2048, 136⟩, ⟨2048, 140⟩, ⟨2048, 144⟩, ⟨2048, 148⟩, ⟨2048, 152⟩, ⟨2048, 156⟩, ⟨2048, 160⟩, ⟨2048, 164⟩, ⟨2048, 168⟩, ⟨2048, 172⟩, ⟨2048, 176⟩, ⟨2048, 180⟩, ⟨2048, 184⟩, ⟨2048, 188⟩, ⟨2048, 192⟩, ⟨2048, 196⟩, ⟨2048, 200⟩, ⟨2048, 204⟩, ⟨2048, 208⟩, ⟨2048, 212⟩, ⟨2048, 216⟩, ⟨2048, 220⟩]

theorem checked : items.all Middle8Principal006Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal006LowerPart001
