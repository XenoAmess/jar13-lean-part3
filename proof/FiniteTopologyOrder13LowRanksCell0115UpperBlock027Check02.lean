module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock027Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock027

open Order13LowRanksCell0115

theorem upperPart02_checked : upperPart02.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart02_checked

end Order13LowRanksCell0115.UpperBlock027

end FiniteTopology
