module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock027Static

open Order13LowRanksCell0124

def targets : Array Rows := #[[8112, 8160, 8176, 8176, 6528, 1536, 1536, 6144, 6144, 0, 0, 0, 0]]

def witnessesPart00 : List (Rows × WeakIncidenceCertificate) := [
  ([8112, 8160, 8176, 8176, 6528, 1536, 1536, 6144, 6144, 0, 0, 0, 0], .archivedOrObstructed (.obstruction ⟨2, [33, 34, 4097, 4098], [130, 258, 2050, 4098]⟩))]

def witnesses : List (Rows × WeakIncidenceCertificate) := witnessesPart00

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .pinned (⟨[27, 30, 31, 31], #[1, 0, 0, 2, 0, 1, 2, 4, 0, 0, 3, 3, 2, 2, 5, 5, 0, 0, 3, 3, 2, 2, 5, 5, 3, 1, 6, 4, 5, 3, 8, 6], 6, [1, 2, 3, 4, 5, 6], [(1, [25, 5]), (2, [21, 13, 6, 3]), (3, [29, 19, 11]), (4, [27, 7]), (5, [23, 15]), (6, [31])], [⟨[6, 6, 25, 25], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]⟩),
  .lowerBeat [27, 31, 31, 31] 7 4,
  .pinned (⟨[30, 30, 31, 31], #[1, 0, 0, 1, 0, 1, 3, 4, 0, 0, 3, 3, 3, 3, 6, 6, 0, 0, 3, 3, 3, 3, 6, 6, 3, 2, 6, 5, 6, 5, 9, 8], 8, [1, 2, 3, 4, 5, 6, 8], [(1, [5, 3]), (2, [25]), (3, [21, 19, 13, 11, 6]), (4, [7]), (5, [29, 27]), (6, [23, 15]), (8, [31])], []⟩),
  .pinned (⟨[30, 31, 31, 31], #[1, 0, 0, 2, 0, 2, 3, 5, 0, 0, 3, 3, 3, 3, 6, 6, 0, 0, 3, 3, 3, 3, 6, 6, 3, 1, 6, 4, 6, 4, 9, 7], 7, [1, 2, 3, 4, 5, 6, 7], [(1, [25]), (2, [5, 3]), (3, [21, 19, 13, 11, 6]), (4, [29, 27]), (5, [7]), (6, [23, 15]), (7, [31])], []⟩)]

def upperPart01 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [31, 31, 31, 31] 7 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00 ++ upperPart01

end Order13LowRanksCell0124.UpperBlock027Static

end FiniteTopology
