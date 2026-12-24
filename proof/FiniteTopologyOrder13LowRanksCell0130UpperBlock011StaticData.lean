module

public import FiniteTopologyOrder13LowRanksCell0130UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0130.UpperBlock011Static

open Order13LowRanksCell0130

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .pinned (⟨[30, 31, 31, 31], #[1, 0, 0, 2, 0, 2, 3, 5, 0, 0, 3, 3, 3, 3, 6, 6, 0, 0, 0, 0, 3, 3, 3, 3, 3, 1, 3, 1, 6, 4, 6, 4], 4, [1, 2, 3, 4, 5, 6], [(1, [27]), (2, [5, 3]), (3, [23, 13, 11, 6]), (4, [31]), (5, [7]), (6, [15])], []⟩),
  .lowerBeat [31, 31, 31, 31] 7 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00

end Order13LowRanksCell0130.UpperBlock011Static

end FiniteTopology
