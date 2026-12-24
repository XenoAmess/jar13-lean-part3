module

public import FiniteTopologyR865DeepSixOriginalFixedRawIndexData
public import FiniteTopologyR865DeepSixRecoveredIndexAddressSound
public import FiniteTopologyR865DeepSixRecoveredRawUnique004_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique008_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique019_02
public import FiniteTopologyR865DeepSixRecoveredRawUnique025_02
public import FiniteTopologyR865DeepSixRecoveredRawUnique026_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique029_03
public import FiniteTopologyR865DeepSixRecoveredRawUnique030_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique031_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique068_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique091_00
public import FiniteTopologyR865DeepSixRecoveredRawUnique093_03

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def group1020 : List (List Rows) := [bucket1020]

private def localParts : List (List Rows) := [
  (RecoveredRawUnique.rows004_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows008_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows019_02.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows025_02.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows026_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows029_03.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows030_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows031_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows068_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows091_00.map OriginalRelabel.raw),
  (RecoveredRawUnique.rows093_03.map OriginalRelabel.raw)
]

private def addresses : List (List (Nat × Nat)) := [
  [(7, 17), (6, 48), (9, 56), (10, 71), (0, 58), (4, 66), (1, 41), (8, 64), (3, 12), (5, 2), (2, 21)]
]

private theorem localFloors : TargetFloorBank 4 localParts.flatten := by
  intro n b row ord size located cover
  exact ((targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower004_00 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower008_00 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower019_02 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower025_02 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower026_00 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower029_03 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower030_00 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower031_00 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower068_00 (targetBank_append FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower091_00 FiniteTopology.R865DeepSixThreshold.RecoveredRawUnique.lower093_03))))))))))) ord size
    (by simpa only [localParts, List.flatten_cons, List.flatten_nil, List.append_nil] using located) cover

private theorem vertices_match : rowsAtChunkAddresses localParts addresses =
    group1020.map (fun rows => rows.map some) := by
  decide +kernel

theorem floor1020 : TargetFloorBank 4 group1020.flatten :=
  targetBank_of_address_window localFloors addresses vertices_match

#print axioms floor1020

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
