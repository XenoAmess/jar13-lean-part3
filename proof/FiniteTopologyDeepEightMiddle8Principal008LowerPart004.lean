module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal008Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal008LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 448⟩, ⟨2048, 452⟩, ⟨2048, 456⟩, ⟨2048, 460⟩, ⟨2048, 464⟩, ⟨2048, 468⟩, ⟨2048, 472⟩, ⟨2048, 476⟩, ⟨2048, 480⟩, ⟨2048, 484⟩, ⟨2048, 488⟩, ⟨2048, 492⟩, ⟨2048, 496⟩, ⟨2048, 500⟩, ⟨2048, 504⟩, ⟨2048, 508⟩, ⟨2048, 512⟩, ⟨2048, 516⟩, ⟨2048, 520⟩, ⟨2048, 524⟩, ⟨2048, 528⟩, ⟨2048, 532⟩, ⟨2048, 536⟩, ⟨2048, 540⟩, ⟨2048, 544⟩, ⟨2048, 548⟩, ⟨2048, 552⟩, ⟨2048, 556⟩]

theorem checked : items.all Middle8Principal008Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal008LowerPart004
