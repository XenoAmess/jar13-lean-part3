module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0960
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0972
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0984
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0996
public import FiniteTopologyR865DeepSixRecoveredIndexAddress1008
public import FiniteTopologyR865DeepSixRecoveredIndexAddress1020

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0960 : List (List Rows) :=
  group0960 ++ group0972 ++ group0984 ++ group0996 ++ group1008 ++ group1020

theorem merged_floor0960 : TargetFloorBank 4 merged0960.flatten :=
  (targetBank_flatten_append floor0960 (targetBank_flatten_append floor0972 (targetBank_flatten_append floor0984 (targetBank_flatten_append floor0996 (targetBank_flatten_append floor1008 floor1020)))))

#print axioms merged_floor0960

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
