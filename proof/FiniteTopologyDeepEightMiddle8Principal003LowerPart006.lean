module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal003Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal003LowerPart006

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 672⟩, ⟨2048, 676⟩, ⟨2048, 680⟩, ⟨2048, 684⟩, ⟨2048, 688⟩, ⟨2048, 692⟩, ⟨2048, 696⟩, ⟨2048, 700⟩, ⟨2048, 704⟩, ⟨2048, 708⟩, ⟨2048, 712⟩, ⟨2048, 716⟩, ⟨2048, 720⟩, ⟨2048, 724⟩, ⟨2048, 728⟩, ⟨2048, 732⟩, ⟨2048, 736⟩, ⟨2048, 740⟩, ⟨2048, 744⟩, ⟨2048, 748⟩, ⟨2048, 752⟩, ⟨2048, 756⟩, ⟨2048, 760⟩, ⟨2048, 764⟩, ⟨2048, 768⟩, ⟨2048, 772⟩, ⟨2048, 776⟩, ⟨2048, 780⟩]

theorem checked : items.all Middle8Principal003Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal003LowerPart006
