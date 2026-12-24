module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock103StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock103Static

open Order13LowRanksCell0112

theorem upperPart02_checked : upperPart02.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

end Order13LowRanksCell0112.UpperBlock103Static

end FiniteTopology
