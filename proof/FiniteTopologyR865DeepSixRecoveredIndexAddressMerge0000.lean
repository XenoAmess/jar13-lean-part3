module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0000
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0012
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0024
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0036
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0048
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0060
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0072
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0084
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0096
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0108

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0000 : List (List Rows) :=
  group0000 ++ group0012 ++ group0024 ++ group0036 ++ group0048 ++ group0060 ++ group0072 ++ group0084 ++ group0096 ++ group0108

theorem merged_floor0000 : TargetFloorBank 4 merged0000.flatten :=
  (targetBank_flatten_append floor0000 (targetBank_flatten_append floor0012 (targetBank_flatten_append floor0024 (targetBank_flatten_append floor0036 (targetBank_flatten_append floor0048 (targetBank_flatten_append floor0060 (targetBank_flatten_append floor0072 (targetBank_flatten_append floor0084 (targetBank_flatten_append floor0096 floor0108)))))))))

#print axioms merged_floor0000

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
