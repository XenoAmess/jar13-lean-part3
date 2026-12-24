module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0360
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0372
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0384
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0396
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0408
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0420
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0432
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0444
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0456
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0468

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0360 : List (List Rows) :=
  group0360 ++ group0372 ++ group0384 ++ group0396 ++ group0408 ++ group0420 ++ group0432 ++ group0444 ++ group0456 ++ group0468

theorem merged_floor0360 : TargetFloorBank 4 merged0360.flatten :=
  (targetBank_flatten_append floor0360 (targetBank_flatten_append floor0372 (targetBank_flatten_append floor0384 (targetBank_flatten_append floor0396 (targetBank_flatten_append floor0408 (targetBank_flatten_append floor0420 (targetBank_flatten_append floor0432 (targetBank_flatten_append floor0444 (targetBank_flatten_append floor0456 floor0468)))))))))

#print axioms merged_floor0360

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
