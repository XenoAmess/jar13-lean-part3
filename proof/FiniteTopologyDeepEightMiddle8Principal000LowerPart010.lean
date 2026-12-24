module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart010

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1120⟩, ⟨2048, 1124⟩, ⟨2048, 1128⟩, ⟨2048, 1132⟩, ⟨2048, 1136⟩, ⟨2048, 1140⟩, ⟨2048, 1144⟩, ⟨2048, 1148⟩, ⟨2048, 1152⟩, ⟨2048, 1156⟩, ⟨2048, 1160⟩, ⟨2048, 1164⟩, ⟨2048, 1168⟩, ⟨2048, 1172⟩, ⟨2048, 1176⟩, ⟨2048, 1180⟩, ⟨2048, 1184⟩, ⟨2048, 1188⟩, ⟨2048, 1192⟩, ⟨2048, 1196⟩, ⟨2048, 1200⟩, ⟨2048, 1204⟩, ⟨2048, 1208⟩, ⟨2048, 1212⟩, ⟨2048, 1216⟩, ⟨2048, 1220⟩, ⟨2048, 1224⟩, ⟨2048, 1228⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart010
