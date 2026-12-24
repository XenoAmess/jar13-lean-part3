module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal009Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal009LowerPart002

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 224⟩, ⟨2048, 228⟩, ⟨2048, 232⟩, ⟨2048, 236⟩, ⟨2048, 240⟩, ⟨2048, 244⟩, ⟨2048, 248⟩, ⟨2048, 252⟩, ⟨2048, 256⟩, ⟨2048, 260⟩, ⟨2048, 264⟩, ⟨2048, 268⟩, ⟨2048, 272⟩, ⟨2048, 276⟩, ⟨2048, 280⟩, ⟨2048, 284⟩, ⟨2048, 288⟩, ⟨2048, 292⟩, ⟨2048, 296⟩, ⟨2048, 300⟩, ⟨2048, 304⟩, ⟨2048, 308⟩, ⟨2048, 312⟩, ⟨2048, 316⟩, ⟨2048, 320⟩, ⟨2048, 324⟩, ⟨2048, 328⟩, ⟨2048, 332⟩]

theorem checked : items.all Middle8Principal009Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal009LowerPart002
