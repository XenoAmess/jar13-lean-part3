module

public import FiniteTopologyR865DeepSixShape337Split013Columns
public import FiniteTopologyR865DeepSixShape337Split013Leaves001
public import FiniteTopologyR865DeepSixShape337Split013Leaves002

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_013_00_01 : subtreeCheck 13 [column013 0, column013 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 13 [column013 0, column013 1]).available = [column013 1, column013 2, column013 3, column013 4, column013 5, column013 6, column013 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_013_00_01_01, checked_013_00_01_02, checked_013_00_01_03, checked_013_00_01_04, checked_013_00_01_05, checked_013_00_01_06, checked_013_00_01_07, Bool.true_and]

#print axioms checked_013_00_01

end FiniteTopology.R865DeepSixThreshold.Shape337
