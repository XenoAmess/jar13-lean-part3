module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal013Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal013LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1760⟩, ⟨2048, 1764⟩, ⟨2048, 1768⟩, ⟨2048, 1772⟩, ⟨2048, 1776⟩, ⟨2048, 1780⟩, ⟨2048, 1784⟩, ⟨2048, 1788⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle6Principal013Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal013LowerPart004
