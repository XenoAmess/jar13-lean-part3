module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0600
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0612
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0624
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0636
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0648
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0660
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0672
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0684
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0696
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0708

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0600 : List (List Rows) :=
  group0600 ++ group0612 ++ group0624 ++ group0636 ++ group0648 ++ group0660 ++ group0672 ++ group0684 ++ group0696 ++ group0708

theorem merged_floor0600 : TargetFloorBank 4 merged0600.flatten :=
  (targetBank_flatten_append floor0600 (targetBank_flatten_append floor0612 (targetBank_flatten_append floor0624 (targetBank_flatten_append floor0636 (targetBank_flatten_append floor0648 (targetBank_flatten_append floor0660 (targetBank_flatten_append floor0672 (targetBank_flatten_append floor0684 (targetBank_flatten_append floor0696 floor0708)))))))))

#print axioms merged_floor0600

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
