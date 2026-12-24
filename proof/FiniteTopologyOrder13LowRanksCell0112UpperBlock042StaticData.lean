module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock042Static

open Order13LowRanksCell0112

def targets : Array Rows := #[[7776, 8112, 8144, 8160, 6912, 1536, 6144, 5120, 6144, 0, 0, 0, 0], [7776, 8112, 8144, 8160, 6912, 2560, 5120, 5120, 6144, 0, 0, 0, 0], [7776, 8112, 8144, 8160, 6912, 4608, 3072, 5120, 6144, 0, 0, 0, 0], [7776, 8112, 8144, 8160, 7424, 1536, 6144, 1536, 6144, 0, 0, 0, 0], [7776, 8112, 8144, 8160, 7424, 2560, 5120, 1536, 6144, 0, 0, 0, 0]]

def witnessesPart00 : List (Rows × WeakIncidenceCertificate) := [
  ([7776, 8112, 8144, 8160, 6912, 1536, 6144, 5120, 6144, 0, 0, 0, 0], .weakTrace 9 false [0, 2, 3, 4, 1]),
  ([7776, 8112, 8144, 8160, 6912, 2560, 5120, 5120, 6144, 0, 0, 0, 0], .weakTrace 9 false [0, 2, 3, 4, 1]),
  ([7776, 8112, 8144, 8160, 6912, 4608, 3072, 5120, 6144, 0, 0, 0, 0], .weakTrace 9 false [0, 2, 3, 4, 1]),
  ([7776, 8112, 8144, 8160, 7424, 1536, 6144, 1536, 6144, 0, 0, 0, 0], .archivedOrObstructed (.obstruction ⟨2, [33, 34, 258, 4097, 4352], [68, 264, 2050, 2052, 2064, 2304, 4098, 4100, 4112, 4352]⟩)),
  ([7776, 8112, 8144, 8160, 7424, 2560, 5120, 1536, 6144, 0, 0, 0, 0], .archivedOrObstructed (.obstruction ⟨2, [33, 34, 258, 4097, 4352], [68, 72, 1026, 1028, 1032, 1040, 1152, 4098, 4100, 4104, 4112, 4352]⟩))]

def witnesses : List (Rows × WeakIncidenceCertificate) := witnessesPart00

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .pinned (⟨[6, 27, 29, 30], #[1, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 2, 1, 2, 3, 4, 0, 0, 1, 1, 1, 1, 3, 3, 2, 2, 3, 3, 3, 3, 5, 5], 5, [0, 1, 2, 3, 4, 5], [(0, [5, 3]), (1, [21, 19, 12, 10, 9, 6]), (2, [25, 13, 11, 7]), (3, [29, 27, 23, 14]), (4, [15]), (5, [31])], [⟨[3, 10, 21, 29], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩, ⟨[3, 12, 19, 29], 1, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩, ⟨[3, 12, 21, 27], 2, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩, ⟨[5, 10, 19, 29], 2, #[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩, ⟨[5, 10, 21, 27], 1, #[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩, ⟨[5, 12, 19, 27], 0, #[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩, ⟨[10, 11, 21, 21], 3, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩, ⟨[10, 13, 19, 21], 4, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩, ⟨[11, 12, 19, 21], 4, #[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 12, 11]⟩, ⟨[12, 13, 19, 19], 3, #[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩]⟩),
  .lowerBeat [6, 27, 29, 31] 8 4,
  .pinned (⟨[6, 27, 30, 31], #[1, 0, 0, 1, 0, 0, 2, 3, 0, 1, 2, 3, 1, 2, 4, 5, 0, 0, 2, 2, 1, 1, 4, 4, 2, 2, 4, 4, 3, 3, 6, 6], 6, [0, 1, 2, 3, 4, 5, 6], [(0, [5]), (1, [21, 12, 9, 3]), (2, [25, 19, 13, 10, 6]), (3, [29, 11, 7]), (4, [27, 23, 14]), (5, [15]), (6, [31])], []⟩),
  .lowerBeat [6, 27, 31, 31] 8 4]

def upperPart01 : List (StaticOrPinnedLowerIncidence) := [
  .pinned (⟨[6, 30, 31, 31], #[1, 0, 0, 1, 0, 1, 3, 4, 0, 1, 2, 3, 2, 3, 5, 6, 0, 0, 2, 2, 2, 2, 5, 5, 2, 2, 4, 4, 4, 4, 7, 7], 7, [1, 2, 3, 4, 5, 6, 7], [(1, [9, 5, 3]), (2, [25, 21, 19, 12, 10]), (3, [13, 11, 6]), (4, [29, 27, 7]), (5, [23, 14]), (6, [15]), (7, [31])], []⟩),
  .lowerBeat [6, 31, 31, 31] 8 4,
  .lowerBeat [14, 14, 19, 19] 8 4,
  .lowerBeat [14, 14, 19, 21] 8 4]

def upperPart02 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [14, 14, 19, 23] 8 4,
  .lowerBeat [14, 14, 19, 29] 8 4,
  .lowerBeat [14, 14, 19, 31] 8 4,
  .lowerBeat [14, 14, 23, 23] 8 4]

def upperPart03 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [14, 14, 23, 27] 8 4,
  .lowerBeat [14, 14, 23, 31] 8 4,
  .lowerBeat [14, 14, 31, 31] 8 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00 ++ upperPart01 ++ upperPart02 ++ upperPart03

end Order13LowRanksCell0112.UpperBlock042Static

end FiniteTopology
