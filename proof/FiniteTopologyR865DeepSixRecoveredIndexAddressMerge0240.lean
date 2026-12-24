module

public import FiniteTopologyR865DeepSixRecoveredIndexAddress0240
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0252
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0264
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0276
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0288
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0300
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0312
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0324
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0336
public import FiniteTopologyR865DeepSixRecoveredIndexAddress0348

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def merged0240 : List (List Rows) :=
  group0240 ++ group0252 ++ group0264 ++ group0276 ++ group0288 ++ group0300 ++ group0312 ++ group0324 ++ group0336 ++ group0348

theorem merged_floor0240 : TargetFloorBank 4 merged0240.flatten :=
  (targetBank_flatten_append floor0240 (targetBank_flatten_append floor0252 (targetBank_flatten_append floor0264 (targetBank_flatten_append floor0276 (targetBank_flatten_append floor0288 (targetBank_flatten_append floor0300 (targetBank_flatten_append floor0312 (targetBank_flatten_append floor0324 (targetBank_flatten_append floor0336 floor0348)))))))))

#print axioms merged_floor0240

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
