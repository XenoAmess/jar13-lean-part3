module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock003Static

open Order13RankSevenCell0081

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [102, 123, 125] 7 3,
  .lowerBeat [102, 123, 127] 7 3,
  .lowerBeat [102, 125, 127] 7 3,
  .lowerBeat [102, 127, 127] 7 3]

def upperPart01 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [108, 115, 127] 7 3,
  .lowerBeat [108, 119, 123] 7 3,
  .lowerBeat [108, 119, 127] 7 3,
  .lowerBeat [108, 127, 127] 7 3]

def upperPart02 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [110, 115, 125] 7 3,
  .lowerBeat [110, 115, 127] 7 3,
  .lowerBeat [110, 117, 123] 7 3,
  .lowerBeat [110, 117, 127] 7 3]

def upperPart03 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [110, 119, 123] 7 3,
  .lowerBeat [110, 119, 125] 7 3,
  .lowerBeat [110, 119, 127] 7 3,
  .lowerBeat [110, 125, 127] 7 3]

def upperPart04 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [110, 127, 127] 7 3,
  .pinned (⟨[112, 127, 127], #[1, 0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 2, 1, 2, 2, 3, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3, 2, 4, 3, 4, 3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3, 2, 4, 3, 4, 3, 2, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, 4, 2, 3, 1, 5, 3, 4, 2, 5, 3, 4, 2, 6, 4, 5, 3], 3, [0, 1, 2, 3], [(0, [99]), (1, [115, 107, 103, 83, 75, 71, 51, 43, 39, 25, 21, 19, 12, 10, 9, 6, 5, 3]), (2, [123, 119, 111, 91, 87, 79, 59, 55, 47, 29, 27, 23, 14, 13, 11, 7]), (3, [127, 95, 63, 31, 15])], []⟩),
  .pinned (⟨[114, 125, 127], #[1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 2, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3, 2, 4, 3, 4, 3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3, 2, 4, 3, 4, 3, 2, 1, 1, 0, 3, 2, 2, 1, 3, 2, 2, 1, 4, 3, 3, 2, 4, 2, 3, 1, 5, 3, 4, 2, 5, 3, 4, 2, 6, 4, 5, 3], 3, [0, 1, 2, 3], [(0, [99, 10, 6, 3]), (1, [115, 107, 103, 83, 75, 71, 51, 43, 39, 25, 21, 19, 14, 12, 11, 9, 7, 5]), (2, [123, 119, 111, 91, 87, 79, 59, 55, 47, 29, 27, 23, 15, 13]), (3, [127, 95, 63, 31])], []⟩),
  .pinned (⟨[114, 127, 127], #[1, 0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 2, 1, 2, 2, 3, 0, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 3, 2, 2, 4, 4, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3, 2, 4, 3, 4, 3, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3, 2, 4, 3, 4, 3, 2, 1, 0, -1, 3, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 4, 2, 2, 0, 5, 3, 3, 1, 5, 3, 3, 1, 6, 4, 4, 2], 2, [-1, 0, 1, 2, 3, 4], [(-1, [99]), (0, [115, 107, 103]), (1, [123, 119, 111, 83, 75, 71, 51, 43, 39, 25, 21, 12, 10, 9, 6, 5, 3]), (2, [127, 91, 87, 79, 59, 55, 47, 29, 19, 14, 13, 11, 7]), (3, [95, 63, 27, 23, 15]), (4, [31])], []⟩)]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00 ++ upperPart01 ++ upperPart02 ++ upperPart03 ++ upperPart04

end Order13RankSevenCell0081.UpperBlock003Static

end FiniteTopology
