module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0840
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0852
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0864
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0876
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0888
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0900
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0912
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0924
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0936
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0948

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0840 : List (List Rows) :=
  group0840 ++ group0852 ++ group0864 ++ group0876 ++ group0888 ++ group0900 ++ group0912 ++ group0924 ++ group0936 ++ group0948

theorem merged_floor0840 : TargetFloorBank 4 merged0840.flatten :=
  (targetBank_flatten_append floor0840 (targetBank_flatten_append floor0852 (targetBank_flatten_append floor0864 (targetBank_flatten_append floor0876 (targetBank_flatten_append floor0888 (targetBank_flatten_append floor0900 (targetBank_flatten_append floor0912 (targetBank_flatten_append floor0924 (targetBank_flatten_append floor0936 floor0948)))))))))

#print axioms merged_floor0840

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
