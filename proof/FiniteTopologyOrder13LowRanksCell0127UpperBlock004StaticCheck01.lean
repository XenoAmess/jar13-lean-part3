module

public import FiniteTopologyOrder13LowRanksCell0127UpperBlock004StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0127.UpperBlock004Static

open Order13LowRanksCell0127

theorem upperPart00_checked : upperPart00.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0127.UpperBlock004Static

end FiniteTopology
