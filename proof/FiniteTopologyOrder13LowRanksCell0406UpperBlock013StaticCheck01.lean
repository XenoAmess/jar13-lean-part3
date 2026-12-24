module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock013StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock013Static

open Order13LowRanksCell0406

theorem upperPart02_checked : upperPart02.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

theorem upperPart03_checked : upperPart03.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart03_checked

theorem upperPart04_checked : upperPart04.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart04_checked

end Order13LowRanksCell0406.UpperBlock013Static

end FiniteTopology
