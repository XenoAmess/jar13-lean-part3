module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0480
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0492
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0504
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0516
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0528
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0540
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0552
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0564
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0576
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0588

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0480 : List (List Rows) :=
  group0480 ++ group0492 ++ group0504 ++ group0516 ++ group0528 ++ group0540 ++ group0552 ++ group0564 ++ group0576 ++ group0588

theorem merged_floor0480 : TargetFloorBank 4 merged0480.flatten :=
  (targetBank_flatten_append floor0480 (targetBank_flatten_append floor0492 (targetBank_flatten_append floor0504 (targetBank_flatten_append floor0516 (targetBank_flatten_append floor0528 (targetBank_flatten_append floor0540 (targetBank_flatten_append floor0552 (targetBank_flatten_append floor0564 (targetBank_flatten_append floor0576 floor0588)))))))))

#print axioms merged_floor0480

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
