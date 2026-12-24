module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal005Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal005LowerPart003

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 336⟩, ⟨2048, 340⟩, ⟨2048, 344⟩, ⟨2048, 348⟩, ⟨2048, 352⟩, ⟨2048, 356⟩, ⟨2048, 360⟩, ⟨2048, 364⟩, ⟨2048, 368⟩, ⟨2048, 372⟩, ⟨2048, 376⟩, ⟨2048, 380⟩, ⟨2048, 384⟩, ⟨2048, 388⟩, ⟨2048, 392⟩, ⟨2048, 396⟩, ⟨2048, 400⟩, ⟨2048, 404⟩, ⟨2048, 408⟩, ⟨2048, 412⟩, ⟨2048, 416⟩, ⟨2048, 420⟩, ⟨2048, 424⟩, ⟨2048, 428⟩, ⟨2048, 432⟩, ⟨2048, 436⟩, ⟨2048, 440⟩, ⟨2048, 444⟩]

theorem checked : items.all Middle8Principal005Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal005LowerPart003
