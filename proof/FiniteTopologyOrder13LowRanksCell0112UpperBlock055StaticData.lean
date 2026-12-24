module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock055Static

open Order13LowRanksCell0112

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [14, 19, 19, 31] 8 4,
  .lowerBeat [14, 19, 21, 25] 8 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00

end Order13LowRanksCell0112.UpperBlock055Static

end FiniteTopology
