module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock094StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock094Static

open Order13LowRanksCell0113

theorem upperPart04_checked : upperPart04.all (checkStaticOrPinnedLowerIncidence 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0113.UpperBlock094Static

end FiniteTopology
