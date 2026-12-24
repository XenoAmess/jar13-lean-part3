module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal015Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal015LowerPart003

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 768⟩, ⟨2048, 772⟩, ⟨2048, 776⟩, ⟨2048, 780⟩, ⟨2048, 784⟩, ⟨2048, 788⟩, ⟨2048, 792⟩, ⟨2048, 796⟩, ⟨2048, 800⟩, ⟨2048, 804⟩, ⟨2048, 808⟩, ⟨2048, 812⟩, ⟨2048, 816⟩, ⟨2048, 820⟩, ⟨2048, 824⟩, ⟨2048, 828⟩, ⟨2048, 832⟩, ⟨2048, 836⟩, ⟨2048, 840⟩, ⟨2048, 844⟩, ⟨2048, 848⟩, ⟨2048, 852⟩, ⟨2048, 856⟩, ⟨2048, 860⟩, ⟨2048, 864⟩, ⟨2048, 868⟩, ⟨2048, 872⟩, ⟨2048, 876⟩, ⟨2048, 880⟩, ⟨2048, 884⟩, ⟨2048, 888⟩, ⟨2048, 892⟩, ⟨2048, 896⟩, ⟨2048, 900⟩, ⟨2048, 904⟩, ⟨2048, 908⟩, ⟨2048, 912⟩, ⟨2048, 916⟩, ⟨2048, 920⟩, ⟨2048, 924⟩, ⟨2048, 928⟩, ⟨2048, 932⟩, ⟨2048, 936⟩, ⟨2048, 940⟩, ⟨2048, 944⟩, ⟨2048, 948⟩, ⟨2048, 952⟩, ⟨2048, 956⟩, ⟨2048, 960⟩, ⟨2048, 964⟩, ⟨2048, 968⟩, ⟨2048, 972⟩, ⟨2048, 976⟩, ⟨2048, 980⟩, ⟨2048, 984⟩, ⟨2048, 988⟩, ⟨2048, 992⟩, ⟨2048, 996⟩, ⟨2048, 1000⟩, ⟨2048, 1004⟩, ⟨2048, 1008⟩, ⟨2048, 1012⟩, ⟨2048, 1016⟩, ⟨2048, 1020⟩]

theorem checked : items.all Middle5Principal015Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal015LowerPart003
