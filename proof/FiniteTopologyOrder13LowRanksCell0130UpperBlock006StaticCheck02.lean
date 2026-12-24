module

public import FiniteTopologyOrder13LowRanksCell0130UpperBlock006StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0130.UpperBlock006Static

open Order13LowRanksCell0130

theorem upperPart03_checked : upperPart03.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart03_checked

theorem upperPart04_checked : upperPart04.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0130.UpperBlock006Static

end FiniteTopology
