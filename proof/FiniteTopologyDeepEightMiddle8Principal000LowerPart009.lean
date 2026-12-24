module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart009

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1008⟩, ⟨2048, 1012⟩, ⟨2048, 1016⟩, ⟨2048, 1020⟩, ⟨2048, 1024⟩, ⟨2048, 1028⟩, ⟨2048, 1032⟩, ⟨2048, 1036⟩, ⟨2048, 1040⟩, ⟨2048, 1044⟩, ⟨2048, 1048⟩, ⟨2048, 1052⟩, ⟨2048, 1056⟩, ⟨2048, 1060⟩, ⟨2048, 1064⟩, ⟨2048, 1068⟩, ⟨2048, 1072⟩, ⟨2048, 1076⟩, ⟨2048, 1080⟩, ⟨2048, 1084⟩, ⟨2048, 1088⟩, ⟨2048, 1092⟩, ⟨2048, 1096⟩, ⟨2048, 1100⟩, ⟨2048, 1104⟩, ⟨2048, 1108⟩, ⟨2048, 1112⟩, ⟨2048, 1116⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart009
