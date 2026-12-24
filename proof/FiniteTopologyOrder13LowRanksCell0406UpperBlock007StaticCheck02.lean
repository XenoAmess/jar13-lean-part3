module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock007StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock007Static

open Order13LowRanksCell0406

theorem upperPart04_checked : upperPart04.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0406.UpperBlock007Static

end FiniteTopology
