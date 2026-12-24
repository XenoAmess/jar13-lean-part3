module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart011

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1232⟩, ⟨2048, 1236⟩, ⟨2048, 1240⟩, ⟨2048, 1244⟩, ⟨2048, 1248⟩, ⟨2048, 1252⟩, ⟨2048, 1256⟩, ⟨2048, 1260⟩, ⟨2048, 1264⟩, ⟨2048, 1268⟩, ⟨2048, 1272⟩, ⟨2048, 1276⟩, ⟨2048, 1280⟩, ⟨2048, 1284⟩, ⟨2048, 1288⟩, ⟨2048, 1292⟩, ⟨2048, 1296⟩, ⟨2048, 1300⟩, ⟨2048, 1304⟩, ⟨2048, 1308⟩, ⟨2048, 1312⟩, ⟨2048, 1316⟩, ⟨2048, 1320⟩, ⟨2048, 1324⟩, ⟨2048, 1328⟩, ⟨2048, 1332⟩, ⟨2048, 1336⟩, ⟨2048, 1340⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart011
