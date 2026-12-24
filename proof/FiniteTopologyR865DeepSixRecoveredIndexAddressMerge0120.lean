module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0120
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0132
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0144
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0156
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0168
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0180
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0192
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0204
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0216
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0228

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0120 : List (List Rows) :=
  group0120 ++ group0132 ++ group0144 ++ group0156 ++ group0168 ++ group0180 ++ group0192 ++ group0204 ++ group0216 ++ group0228

theorem merged_floor0120 : TargetFloorBank 4 merged0120.flatten :=
  (targetBank_flatten_append floor0120 (targetBank_flatten_append floor0132 (targetBank_flatten_append floor0144 (targetBank_flatten_append floor0156 (targetBank_flatten_append floor0168 (targetBank_flatten_append floor0180 (targetBank_flatten_append floor0192 (targetBank_flatten_append floor0204 (targetBank_flatten_append floor0216 floor0228)))))))))

#print axioms merged_floor0120

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
