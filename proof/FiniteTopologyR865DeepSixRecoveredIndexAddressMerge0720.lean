module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0720
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0732
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0744
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0756
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0768
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0780
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0792
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0804
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0816
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0828

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0720 : List (List Rows) :=
  group0720 ++ group0732 ++ group0744 ++ group0756 ++ group0768 ++ group0780 ++ group0792 ++ group0804 ++ group0816 ++ group0828

theorem merged_floor0720 : TargetFloorBank 4 merged0720.flatten :=
  (targetBank_flatten_append floor0720 (targetBank_flatten_append floor0732 (targetBank_flatten_append floor0744 (targetBank_flatten_append floor0756 (targetBank_flatten_append floor0768 (targetBank_flatten_append floor0780 (targetBank_flatten_append floor0792 (targetBank_flatten_append floor0804 (targetBank_flatten_append floor0816 floor0828)))))))))

#print axioms merged_floor0720

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
