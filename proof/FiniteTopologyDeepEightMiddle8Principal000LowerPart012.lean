module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart012

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1344⟩, ⟨2048, 1348⟩, ⟨2048, 1352⟩, ⟨2048, 1356⟩, ⟨2048, 1360⟩, ⟨2048, 1364⟩, ⟨2048, 1368⟩, ⟨2048, 1372⟩, ⟨2048, 1376⟩, ⟨2048, 1380⟩, ⟨2048, 1384⟩, ⟨2048, 1388⟩, ⟨2048, 1392⟩, ⟨2048, 1396⟩, ⟨2048, 1400⟩, ⟨2048, 1404⟩, ⟨2048, 1408⟩, ⟨2048, 1412⟩, ⟨2048, 1416⟩, ⟨2048, 1420⟩, ⟨2048, 1424⟩, ⟨2048, 1428⟩, ⟨2048, 1432⟩, ⟨2048, 1436⟩, ⟨2048, 1440⟩, ⟨2048, 1444⟩, ⟨2048, 1448⟩, ⟨2048, 1452⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart012
