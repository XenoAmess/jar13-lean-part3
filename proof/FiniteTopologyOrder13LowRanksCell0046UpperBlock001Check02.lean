module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock001Data

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.UpperBlock001

open Order13LowRanksCell0046

theorem witnessesPart08_checked : witnessesPart08.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart08_checked

theorem upperPart00_checked : upperPart00.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0046.UpperBlock001

end FiniteTopology
