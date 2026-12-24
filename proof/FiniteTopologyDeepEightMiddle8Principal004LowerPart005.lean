module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal004Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal004LowerPart005

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 560⟩, ⟨2048, 564⟩, ⟨2048, 568⟩, ⟨2048, 572⟩, ⟨2048, 576⟩, ⟨2048, 580⟩, ⟨2048, 584⟩, ⟨2048, 588⟩, ⟨2048, 592⟩, ⟨2048, 596⟩, ⟨2048, 600⟩, ⟨2048, 604⟩, ⟨2048, 608⟩, ⟨2048, 612⟩, ⟨2048, 616⟩, ⟨2048, 620⟩, ⟨2048, 624⟩, ⟨2048, 628⟩, ⟨2048, 632⟩, ⟨2048, 636⟩, ⟨2048, 640⟩, ⟨2048, 644⟩, ⟨2048, 648⟩, ⟨2048, 652⟩, ⟨2048, 656⟩, ⟨2048, 660⟩, ⟨2048, 664⟩, ⟨2048, 668⟩]

theorem checked : items.all Middle8Principal004Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal004LowerPart005
