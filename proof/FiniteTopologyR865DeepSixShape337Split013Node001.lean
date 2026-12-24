module

public import FiniteTopologyR865DeepSixShape337Split013Columns
public import FiniteTopologyR865DeepSixShape337Split013Node000
public import FiniteTopologyR865DeepSixShape337Split013Leaves000
public import FiniteTopologyR865DeepSixShape337Split013Leaves001

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_013_00_00 : subtreeCheck 13 [column013 0, column013 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 13 [column013 0, column013 0]).available = [column013 0, column013 1, column013 2, column013 3, column013 4, column013 5, column013 6, column013 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_013_00_00_00, checked_013_00_00_01, checked_013_00_00_02, checked_013_00_00_03, checked_013_00_00_04, checked_013_00_00_05, checked_013_00_00_06, checked_013_00_00_07, Bool.true_and]

#print axioms checked_013_00_00

end FiniteTopology.R865DeepSixThreshold.Shape337
