module

public import FiniteTopologyOrder13LowRanksCell0127UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0127.UpperBlock011Static

open Order13LowRanksCell0127

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .pinned (⟨[29, 29, 30, 30], #[1, 0, 0, -1, 0, 1, 1, 2, 0, 0, 1, 1, 3, 3, 4, 4, 0, 1, 0, 1, 3, 4, 3, 4, 3, 3, 3, 3, 6, 6, 6, 6], 6, [-1, 1, 2, 3, 4, 6], [(-1, [3]), (1, [19, 11, 6, 5]), (2, [7]), (3, [27, 22, 13]), (4, [23, 15]), (6, [31])], []⟩),
  .pinned (⟨[29, 29, 30, 31], #[1, 0, 0, 0, 0, 2, 1, 3, 0, 0, 1, 1, 3, 3, 4, 4, 0, 2, 0, 2, 3, 5, 3, 5, 3, 3, 3, 3, 6, 6, 6, 6], 6, [0, 1, 2, 3, 4, 5, 6], [(0, [3]), (1, [11, 6]), (2, [19, 5]), (3, [27, 22, 13, 7]), (4, [15]), (5, [23]), (6, [31])], []⟩),
  .lowerBeat [29, 29, 31, 31] 7 4,
  .pinned (⟨[29, 30, 31, 31], #[1, 0, 0, 1, 0, 2, 2, 4, 0, 0, 2, 2, 3, 3, 5, 5, 0, 2, 0, 2, 3, 5, 3, 5, 3, 3, 3, 3, 6, 6, 6, 6], 6, [1, 2, 3, 4, 5, 6], [(1, [3]), (2, [19, 11, 6, 5]), (3, [27, 22, 13]), (4, [7]), (5, [23, 15]), (6, [31])], []⟩)]

def upperPart01 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [29, 31, 31, 31] 7 4,
  .lowerBeat [31, 31, 31, 31] 7 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00 ++ upperPart01

end Order13LowRanksCell0127.UpperBlock011Static

end FiniteTopology
