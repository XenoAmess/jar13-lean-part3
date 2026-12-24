module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock007Static

open Order13LowRanksCell0124

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [10, 14, 29, 31] 8 4,
  .lowerBeat [10, 14, 31, 31] 8 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00

end Order13LowRanksCell0124.UpperBlock007Static

end FiniteTopology
