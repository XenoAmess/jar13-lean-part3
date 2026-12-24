module

public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0000
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0120
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0240
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0360
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0480
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0600
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0720
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0840
public import FiniteTopologyR865DeepSixRecoveredIndexAddressMerge0960

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex

open R490FloorChecks
open R490FloorChecks.Light (rowsAtChunkAddresses)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem exact_index_has_floor_four : TargetLookupSound 4 bank.contains := by
  have buckets_eq : bank.buckets.toList = merged0000 ++ merged0120 ++ merged0240 ++ merged0360 ++ merged0480 ++ merged0600 ++ merged0720 ++ merged0840 ++ merged0960 := by
    rfl
  apply lookup_sound_of_bucket_floors
  rw [buckets_eq]
  exact (targetBank_flatten_append merged_floor0000 (targetBank_flatten_append merged_floor0120 (targetBank_flatten_append merged_floor0240 (targetBank_flatten_append merged_floor0360 (targetBank_flatten_append merged_floor0480 (targetBank_flatten_append merged_floor0600 (targetBank_flatten_append merged_floor0720 (targetBank_flatten_append merged_floor0840 merged_floor0960))))))))

#print axioms exact_index_has_floor_four

end FiniteTopology.R865DeepSixThreshold.RecoveredRawIndex
