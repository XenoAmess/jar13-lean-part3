module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock057StaticData

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock057Static

open Order13LowRanksCell0112

theorem witnessesPart04_checked : witnessesPart04.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
  decide +kernel

#print axioms witnessesPart04_checked

theorem upperPart00_checked : upperPart00.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
  decide +kernel

#print axioms upperPart00_checked

end Order13LowRanksCell0112.UpperBlock057Static

end FiniteTopology
