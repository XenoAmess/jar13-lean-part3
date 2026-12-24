module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlockHeader
public import FiniteTopologyWeakIncidenceStaticUpperOrbitBlocks

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock001Static

open Order13LowRanksCell0112

def targets : Array Rows := #[]

def witnesses : List (Rows × WeakIncidenceCertificate) := []

def upperPart00 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 14, 19, 27] 8 4,
  .lowerBeat [6, 14, 19, 29] 8 4,
  .lowerBeat [6, 14, 19, 31] 8 4,
  .lowerBeat [6, 14, 23, 25] 8 4]

def upperPart01 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 14, 23, 27] 8 4,
  .lowerBeat [6, 14, 23, 31] 8 4,
  .lowerBeat [6, 14, 25, 25] 8 4,
  .lowerBeat [6, 14, 25, 27] 8 4]

def upperPart02 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 14, 25, 31] 8 4,
  .lowerBeat [6, 14, 27, 27] 8 4,
  .lowerBeat [6, 14, 27, 29] 8 4,
  .lowerBeat [6, 14, 27, 31] 8 4]

def upperPart03 : List (StaticOrPinnedLowerIncidence) := [
  .lowerBeat [6, 14, 31, 31] 8 4]

def upper : List (StaticOrPinnedLowerIncidence) := upperPart00 ++ upperPart01 ++ upperPart02 ++ upperPart03

end Order13LowRanksCell0112.UpperBlock001Static

end FiniteTopology
