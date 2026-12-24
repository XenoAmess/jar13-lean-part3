module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock026StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock026Static

open Order13LowRanksCell0124

theorem upperPart04_checked : upperPart04.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0124.UpperBlock026Static

end FiniteTopology
