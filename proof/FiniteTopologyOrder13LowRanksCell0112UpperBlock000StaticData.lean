module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock000Static

open Order13LowRanksCell0112

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 6, 25, 25] 8 4,
  .lowerBeat [6, 6, 25, 27] 8 4,
  .lowerBeat [6, 6, 25, 31] 8 4,
  .lowerBeat [6, 6, 27, 27] 8 4]

def upperPart01 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 6, 27, 29] 8 4,
  .lowerBeat [6, 6, 27, 31] 8 4,
  .lowerBeat [6, 6, 31, 31] 8 4,
  .lowerBeat [6, 10, 19, 29] 8 4]

def upperPart02 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 10, 19, 31] 8 4,
  .lowerBeat [6, 10, 21, 25] 8 4,
  .lowerBeat [6, 10, 21, 27] 8 4,
  .lowerBeat [6, 10, 21, 29] 8 4]

def upperPart03 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 10, 21, 31] 8 4,
  .lowerBeat [6, 10, 23, 27] 8 4,
  .lowerBeat [6, 10, 23, 29] 8 4,
  .lowerBeat [6, 10, 23, 31] 8 4]

def upperPart04 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 10, 29, 29] 8 4,
  .lowerBeat [6, 10, 29, 31] 8 4,
  .lowerBeat [6, 10, 31, 31] 8 4,
  .lowerBeat [6, 14, 19, 25] 8 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00 ++ upperPart01 ++ upperPart02 ++ upperPart03 ++ upperPart04

end Order13LowRanksCell0112.UpperBlock000Static

end FiniteTopology
